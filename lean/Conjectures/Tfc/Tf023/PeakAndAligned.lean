import Mathlib
import Conjectures.Tfc.Tf022Part02
import Conjectures.Tfc.Tf022Part03
import Conjectures.Tfc.Tf022Part04
import Conjectures.Tfc.Tf022Part05

open MeasureTheory Set Filter TF022Prior
open scoped Topology

namespace TfcTf023

abbrev EucP (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Part 1: Uniqueness of Centered Radial Support Balls -/

theorem centered_ball_unique {N : ℕ} (hN : 1 ≤ N) {u v₁ v₂ : EucP N → ℝ}
    {z₁ z₂ : EucP N} {R₁ R₂ : ℝ}
    (hv₁_ae : ∀ᵐ x ∂volume, v₁ x = u (x + z₁))
    (hR₁ : 0 < R₁) (hv₁_pos : ∀ x, ‖x‖ < R₁ → 0 < v₁ x) (hv₁_zero : ∀ x, R₁ ≤ ‖x‖ → v₁ x = 0)
    (hv₂_ae : ∀ᵐ x ∂volume, v₂ x = u (x + z₂))
    (hR₂ : 0 < R₂) (hv₂_pos : ∀ x, ‖x‖ < R₂ → 0 < v₂ x) (hv₂_zero : ∀ x, R₂ ≤ ‖x‖ → v₂ x = 0) :
    z₁ = z₂ ∧ R₁ = R₂ ∧ v₁ =ᵐ[volume] v₂ := by
  have hshift : ∀ᵐ x ∂volume, v₁ x = v₂ (x + (z₁ - z₂)) := by
    have hqmp : QuasiMeasurePreserving (fun x : EucP N => x + (z₁ - z₂)) volume volume :=
      (measurePreserving_add_right volume (z₁ - z₂)).quasiMeasurePreserving
    filter_upwards [hv₁_ae, hqmp.ae hv₂_ae] with x hx₁ hx₂
    have hadd : x + (z₁ - z₂) + z₂ = x + z₁ := by abel
    rw [hadd] at hx₂
    exact hx₁.trans hx₂.symm
  have hiff : ∀ᵐ x ∂volume, (‖x‖ < R₁ ↔ ‖x + (z₁ - z₂)‖ < R₂) := by
    filter_upwards [hshift] with x hx
    constructor
    · intro hlt
      have hp : 0 < v₂ (x + (z₁ - z₂)) := hx ▸ hv₁_pos x hlt
      by_contra hge
      rw [hv₂_zero _ (le_of_not_gt hge)] at hp
      exact lt_irrefl 0 hp
    · intro hlt
      have hp : 0 < v₁ x := hx.symm ▸ hv₂_pos _ hlt
      by_contra hge
      rw [hv₁_zero _ (le_of_not_gt hge)] at hp
      exact lt_irrefl 0 hp
  have hsub1 : Metric.closedBall (0 : EucP N) R₁ ⊆ Metric.closedBall (z₂ - z₁) R₂ := by
    have hball : Metric.ball (0 : EucP N) R₁ ⊆ Metric.closedBall (z₂ - z₁) R₂ := by
      intro x hx
      by_contra hnot
      let U : Set (EucP N) := Metric.ball (0 : EucP N) R₁ ∩ (Metric.closedBall (z₂ - z₁) R₂)ᶜ
      have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl
      have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hx, hnot⟩
      have hU_zero : volume U = 0 := by
        refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hiff)
        have h1 : ‖y‖ < R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hy.1
        have h2 : ¬ (‖y + (z₁ - z₂)‖ < R₂) := by
          have hn := hy.2
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hn
          have hrew : y - (z₂ - z₁) = y + (z₁ - z₂) := by abel
          rw [hrew] at hn
          linarith
        exact fun h => h2 (h.mp h1)
      exact hU_pos.ne' hU_zero
    rw [← closure_ball (0 : EucP N) hR₁.ne']
    exact closure_minimal hball Metric.isClosed_closedBall
  have hsub2 : Metric.closedBall (z₂ - z₁) R₂ ⊆ Metric.closedBall (0 : EucP N) R₁ := by
    have hball : Metric.ball (z₂ - z₁) R₂ ⊆ Metric.closedBall (0 : EucP N) R₁ := by
      intro x hx
      by_contra hnot
      let U : Set (EucP N) := Metric.ball (z₂ - z₁) R₂ ∩ (Metric.closedBall (0 : EucP N) R₁)ᶜ
      have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl
      have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hx, hnot⟩
      have hU_zero : volume U = 0 := by
        refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hiff)
        have h2 : ‖y + (z₁ - z₂)‖ < R₂ := by
          have hm := hy.1
          rw [Metric.mem_ball, dist_eq_norm] at hm
          rwa [show y - (z₂ - z₁) = y + (z₁ - z₂) by abel] at hm
        have h1 : ¬ (‖y‖ < R₁) := by
          have hn := hy.2
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hn
          linarith
        exact fun h => h1 (h.mpr h2)
      exact hU_pos.ne' hU_zero
    rw [← closure_ball (z₂ - z₁) hR₂.ne']
    exact closure_minimal hball Metric.isClosed_closedBall
  have hcb : Metric.closedBall (0 : EucP N) R₁ = Metric.closedBall (z₂ - z₁) R₂ :=
    Set.Subset.antisymm hsub1 hsub2
  let e₀ : EucP N := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hR_le : R₁ ≤ R₂ := by
    have hp : R₁ • e₀ ∈ Metric.closedBall (z₂ - z₁) R₂ := by
      rw [← hcb, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR₁.le, he₀, mul_one]
    have hm : (-R₁) • e₀ ∈ Metric.closedBall (z₂ - z₁) R₂ := by
      rw [← hcb, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg hR₁.le, he₀, mul_one]
    have htri : ‖R₁ • e₀ - (-R₁) • e₀‖ ≤ ‖R₁ • e₀ - (z₂ - z₁)‖ + ‖(-R₁) • e₀ - (z₂ - z₁)‖ := by
      have := norm_sub_le (R₁ • e₀ - (z₂ - z₁)) ((-R₁) • e₀ - (z₂ - z₁))
      simpa [sub_sub_sub_cancel_right] using this
    have h2R : ‖R₁ • e₀ - (-R₁) • e₀‖ = 2 * R₁ := by
      rw [neg_smul, sub_neg_eq_add, ← two_smul ℝ (R₁ • e₀), smul_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), he₀, mul_one]
    rw [Metric.mem_closedBall, dist_eq_norm] at hp hm
    linarith
  have hR_ge : R₂ ≤ R₁ := by
    have hp : (z₂ - z₁) + R₂ • e₀ ∈ Metric.closedBall (0 : EucP N) R₁ := by
      rw [hcb, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hR₂.le, he₀, mul_one]
    have hm : (z₂ - z₁) + (-R₂) • e₀ ∈ Metric.closedBall (0 : EucP N) R₁ := by
      rw [hcb, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg hR₂.le, he₀, mul_one]
    have htri : ‖((z₂ - z₁) + R₂ • e₀) - ((z₂ - z₁) + (-R₂) • e₀)‖ ≤
        ‖(z₂ - z₁) + R₂ • e₀‖ + ‖(z₂ - z₁) + (-R₂) • e₀‖ := norm_sub_le _ _
    have h2R : ‖((z₂ - z₁) + R₂ • e₀) - ((z₂ - z₁) + (-R₂) • e₀)‖ = 2 * R₂ := by
      rw [add_sub_add_left_eq_sub, neg_smul, sub_neg_eq_add, ← two_smul ℝ (R₂ • e₀), smul_smul,
        norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
    rw [Metric.mem_closedBall, dist_zero_right] at hp hm
    linarith
  have hReq : R₁ = R₂ := le_antisymm hR_le hR_ge
  have hz : z₁ = z₂ := by
    by_contra hne
    let a : EucP N := z₂ - z₁
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    let x : EucP N := (-R₁ / ‖a‖) • a
    have hx_mem : x ∈ Metric.closedBall (z₂ - z₁) R₂ := by
      rw [← hcb, Metric.mem_closedBall, dist_zero_right]
      dsimp only [x]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hR₁, abs_of_pos ha_pos,
        div_mul_cancel₀ _ ha_pos.ne']
    rw [Metric.mem_closedBall, dist_eq_norm] at hx_mem
    have hx_dist : ‖x - a‖ = R₁ + ‖a‖ := by
      have h1 : x - a = (-(R₁ / ‖a‖ + 1)) • a := by
        dsimp only [x]
        rw [show (-R₁ / ‖a‖) • a - a = (-R₁ / ‖a‖) • a - (1 : ℝ) • a by rw [one_smul], ← sub_smul]
        congr 1; ring
      rw [h1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), add_mul,
        div_mul_cancel₀ _ ha_pos.ne', one_mul]
    change ‖x - a‖ ≤ R₂ at hx_mem
    rw [hx_dist, hReq] at hx_mem
    linarith
  refine ⟨hz, hReq, ?_⟩
  subst hz
  exact hshift.mono fun x hx => by simpa using hx

/-! ### Part 2: Peak Ratio Convergence Across All Three Regimes -/

theorem peak_ratio_tendsto_one {N : ℕ} {α p : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ)) (hp : 2 < p)
    {q : ℕ → ℝ} {u₁ u₂ : ℕ → EucP N → ℝ}
    (hq_anti : Antitone q)
    (hqr : ∀ j, 2 * (N : ℝ) * p / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (2 * (N : ℝ) * p / ((N : ℝ) + α))))
    (hu₁ : ∀ j, HardCap.frozenGround N α p (q j) (u₁ j))
    (hu₂ : ∀ j, HardCap.frozenGround N α p (q j) (u₂ j)) :
    Tendsto (fun j => essSup (u₁ j) volume / essSup (u₂ j) volume) atTop (𝓝 1) := by
  let r := 2 * (N : ℝ) * p / ((N : ℝ) + α)
  let M₁ : ℕ → ℝ := fun j => essSup (u₁ j) volume
  let M₂ : ℕ → ℝ := fun j => essSup (u₂ j) volume
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hαN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hNa_pos : 0 < (N : ℝ) + α := by linarith
  have hpr : p < r := by
    dsimp only [r]
    rw [lt_div_iff₀ hNa_pos]
    nlinarith
  have hr2 : 2 < r := hp.trans hpr
  have hgs₁ : ∀ j, TfcTf000.IsGroundState ⟨N, α, p, q j⟩ (u₁ j) := fun j =>
    CriticalScale.from_frozen_one hN hα0 hαn
      (by have : α / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hαN; linarith) (hqr j) (hu₁ j)
  have hgs₂ : ∀ j, TfcTf000.IsGroundState ⟨N, α, p, q j⟩ (u₂ j) := fun j =>
    CriticalScale.from_frozen_one hN hα0 hαn
      (by have : α / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hαN; linarith) (hqr j) (hu₂ j)
  have hM₁_pos : ∀ j, 0 < M₁ j := fun j => (CriticalScale.peak_ae_bound (hgs₁ j)).2
  have hM₂_pos : ∀ j, 0 < M₂ j := fun j => (CriticalScale.peak_ae_bound (hgs₂ j)).2
  rcases lt_trichotomy p (2 * ((N : ℝ) + α) / (N : ℝ)) with hlt | heq | hgt
  · -- Regime 1: r < 4 (Tf022Part03)
    have h3₁ := Conjectures.Tfc.Tf022Part03 N α p hN hα0 hαn hp hlt q u₁ hq_anti hqr hq_lim hu₁
    have h3₂ := Conjectures.Tfc.Tf022Part03 N α p hN hα0 hαn hp hlt q u₂ hq_anti hqr hq_lim hu₂
    dsimp only at h3₁ h3₂
    obtain ⟨_, _, _, _, _, hC_pos, hμ₁⟩ := h3₁
    obtain ⟨_, _, _, _, _, _, hμ₂⟩ := h3₂
    have hratio_μ : Tendsto (fun j => (M₁ j / M₂ j) ^ (2 - q j)) atTop (𝓝 1) := by
      have hdiv := hμ₁.div hμ₂ hC_pos.ne'
      rw [div_self hC_pos.ne'] at hdiv
      refine hdiv.congr' (Eventually.of_forall fun j => ?_)
      dsimp only [Pi.div_apply]
      have hδ : q j - r ≠ 0 := sub_ne_zero.mpr (hqr j).ne'
      rw [div_div_div_cancel_right₀ hδ, Real.div_rpow (hM₁_pos j).le (hM₂_pos j).le]
    have hlog_prod : Tendsto (fun j => (2 - q j) * Real.log (M₁ j / M₂ j)) atTop (𝓝 0) := by
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_μ
      rw [Real.log_one] at hlog
      refine hlog.congr' (Eventually.of_forall fun j => ?_)
      simp only [Function.comp_def]
      rw [Real.log_rpow (div_pos (hM₁_pos j) (hM₂_pos j))]
    have h2q : Tendsto (fun j => 2 - q j) atTop (𝓝 (2 - r)) := tendsto_const_nhds.sub hq_lim
    have h2r_ne : 2 - r ≠ 0 := by linarith
    have hlog_ratio : Tendsto (fun j => Real.log (M₁ j / M₂ j)) atTop (𝓝 0) := by
      have hdiv := hlog_prod.div h2q h2r_ne
      rw [zero_div] at hdiv
      refine hdiv.congr' (Eventually.of_forall fun j => ?_)
      have hne : 2 - q j ≠ 0 := by linarith [hqr j]
      exact mul_div_cancel_left₀ _ hne
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_ratio
    rw [Real.exp_zero] at hexp
    refine hexp.congr' (Eventually.of_forall fun j => ?_)
    simp only [Function.comp_def]
    exact Real.exp_log (div_pos (hM₁_pos j) (hM₂_pos j))
  · -- Regime 2: r = 4 (Tf022Part05)
    have h5₁ := Conjectures.Tfc.Tf022Part05 N α p hN hα0 hαn hp heq q u₁ hq_anti hqr hq_lim hu₁
    have h5₂ := Conjectures.Tfc.Tf022Part05 N α p hN hα0 hαn hp heq q u₂ hq_anti hqr hq_lim hu₂
    dsimp only at h5₁ h5₂
    obtain ⟨_, _, hM₁_sq⟩ := h5₁
    obtain ⟨_, _, hM₂_sq⟩ := h5₂
    have hsq : Tendsto (fun j => (M₁ j / M₂ j) ^ (2 : ℕ)) atTop (𝓝 1) := by
      have hdiv := hM₁_sq.div hM₂_sq one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      have hδ_lim : Tendsto (fun j => q j - r) atTop (𝓝 0) := by
        simpa only [r, sub_self] using hq_lim.sub (tendsto_const_nhds (x := r))
      filter_upwards [hδ_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
      dsimp only [Pi.div_apply]
      have hδ_pos : 0 < q j - r := sub_pos.mpr (hqr j)
      have hlog_ne : |Real.log (q j - r)| ≠ 0 := by
        rw [abs_ne_zero]
        exact (Real.log_neg hδ_pos (by linarith [hj])).ne
      have hC_pos : 0 < (N : ℝ) * Real.Gamma ((N : ℝ) / 2) ^ (2 : ℕ) / (8 * Real.Gamma (N : ℝ)) := by
        have hg1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (N : ℝ) / 2)
        have hg2 := Real.Gamma_pos_of_pos hNpos
        positivity
      have hden_ne : |Real.log (q j - r)| / ((N : ℝ) * Real.Gamma ((N : ℝ) / 2) ^ (2 : ℕ) /
          (8 * Real.Gamma (N : ℝ)) * (q j - r)) ≠ 0 :=
        div_ne_zero hlog_ne (mul_ne_zero hC_pos.ne' hδ_pos.ne')
      change (M₁ j ^ (2 : ℕ) / (|Real.log (q j - r)| / ((N : ℝ) * Real.Gamma ((N : ℝ) / 2) ^ (2 : ℕ) /
          (8 * Real.Gamma (N : ℝ)) * (q j - r)))) /
        (M₂ j ^ (2 : ℕ) / (|Real.log (q j - r)| / ((N : ℝ) * Real.Gamma ((N : ℝ) / 2) ^ (2 : ℕ) /
          (8 * Real.Gamma (N : ℝ)) * (q j - r)))) = (M₁ j / M₂ j) ^ (2 : ℕ)
      rw [div_div_div_cancel_right₀ hden_ne, div_pow]
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' (Eventually.of_forall fun j => ?_)
    simp only [Function.comp_def]
    exact Real.sqrt_sq (div_pos (hM₁_pos j) (hM₂_pos j)).le
  · -- Regime 3: r > 4 (Tf022Part04)
    have h4₁ := Conjectures.Tfc.Tf022Part04 N α p hN hα0 hαn hp hgt q u₁ hq_anti hqr hq_lim hu₁
    have h4₂ := Conjectures.Tfc.Tf022Part04 N α p hN hα0 hαn hp hgt q u₂ hq_anti hqr hq_lim hu₂
    dsimp only at h4₁ h4₂
    obtain ⟨_, _, _, _, U₀₁, hU₁_spec, hU₁_zero, _, _, hA₁_pos, _, hM₁_rate⟩ := h4₁
    obtain ⟨_, _, _, _, U₀₂, hU₂_spec, hU₂_zero, _, _, _, _, hM₂_rate⟩ := h4₂
    have hU_ae : U₀₁ =ᵐ[volume] U₀₂ := by
      let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      filter_upwards [(volume : Measure (EucP N)).ae_ne (0 : EucP N)] with x hx
      rcases lt_or_ge ‖x‖ 1 with hlt1 | hge1
      · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        exact ((hU₂_spec x hxpos hlt1 (U₀₁ x)).mp ((hU₁_spec x hxpos hlt1 (U₀₁ x)).mpr rfl))
      · rw [hU₁_zero x hge1, hU₂_zero x hge1]
    have hA_eq : (∫ x : EucP N, (U₀₁ x) ^ (2 : ℕ)) = ∫ x : EucP N, (U₀₂ x) ^ (2 : ℕ) :=
      integral_congr_ae (hU_ae.mono fun x hx => by dsimp only; rw [hx])
    rw [← hA_eq] at hM₂_rate
    have hm_pos : 0 < (N : ℝ) - α := sub_pos.mpr hαN
    have hL_pos : 0 < (r * (p - 2) / (2 * (r - p))) ^ (1 / (r - 2)) :=
      Real.rpow_pos_of_pos (div_pos (mul_pos (by linarith) (by linarith)) (mul_pos two_pos (by linarith))) _
    have hVb_pos : 0 < ((r * (p - 2) / (2 * (r - p))) ^ (1 / (r - 2))) ^ (2 - p) +
        ((r * (p - 2) / (2 * (r - p))) ^ (1 / (r - 2))) ^ (r - p) :=
      (add_pos (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _))
    have hc₀_pos : 0 < Real.Gamma (((N : ℝ) - α) / 2) / ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2)) :=
      div_pos (Real.Gamma_pos_of_pos (by linarith))
        (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith)))
    have ha₀_pos : 0 < (Real.Gamma (((N : ℝ) - α) / 2) / ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2))) ^ (-1 / α) :=
      Real.rpow_pos_of_pos hc₀_pos _
    have hCR_pos : 0 < (Real.Gamma (((N : ℝ) - α) / 2) / ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2))) ^ (-1 / α) *
        (((r * (p - 2) / (2 * (r - p))) ^ (1 / (r - 2))) ^ (2 - p) +
          ((r * (p - 2) / (2 * (r - p))) ^ (1 / (r - 2))) ^ (r - p)) ^ (-1 / ((N : ℝ) - α)) :=
      mul_pos ha₀_pos (Real.rpow_pos_of_pos hVb_pos _)
    have hCstar_pos : 0 < Real.Gamma (((N : ℝ) - α) / 2) /
        ((2 : ℝ) ^ α * Real.pi ^ (α / 2) * Real.Gamma (((N : ℝ) + α) / 2)) *
        (Real.Gamma (N : ℝ) / Real.Gamma ((N : ℝ) / 2)) ^ (α / (N : ℝ)) := by
      have hg1 := Real.Gamma_pos_of_pos (by linarith : 0 < ((N : ℝ) - α) / 2)
      have hg2 := Real.Gamma_pos_of_pos (by linarith : 0 < ((N : ℝ) + α) / 2)
      have hg3 := Real.Gamma_pos_of_pos hNpos
      have hg4 := Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) / 2)
      exact mul_pos (div_pos hg1 (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
        (Real.rpow_pos_of_pos Real.pi_pos _)) hg2))
        (Real.rpow_pos_of_pos (div_pos hg3 hg4) _)
    have hd_pos : 0 < (Real.Gamma (((N : ℝ) - α) / 2) /
        ((2 : ℝ) ^ α * Real.pi ^ (α / 2) * Real.Gamma (((N : ℝ) + α) / 2)) *
        (Real.Gamma (N : ℝ) / Real.Gamma ((N : ℝ) / 2)) ^ (α / (N : ℝ))) ^ (-(N : ℝ) / α) :=
      Real.rpow_pos_of_pos hCstar_pos _
    have hθ_pos : 0 < ((N : ℝ) + α) / ((N : ℝ) * p * (r - 2)) :=
      div_pos hNa_pos (mul_pos (mul_pos hNpos (by linarith)) (by linarith))
    have hlim_pos : 0 < (((Real.Gamma (((N : ℝ) - α) / 2) / ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2))) ^ (-1 / α) *
        (((r * (p - 2) / (2 * (r - p))) ^ (1 / (r - 2))) ^ (2 - p) +
          ((r * (p - 2) / (2 * (r - p))) ^ (1 / (r - 2))) ^ (r - p)) ^ (-1 / ((N : ℝ) - α))) ^ N *
        (∫ x : EucP N, (U₀₁ x) ^ (2 : ℕ)) /
        (((N : ℝ) + α) / ((N : ℝ) * p * (r - 2)) *
          (Real.Gamma (((N : ℝ) - α) / 2) /
            ((2 : ℝ) ^ α * Real.pi ^ (α / 2) * Real.Gamma (((N : ℝ) + α) / 2)) *
            (Real.Gamma (N : ℝ) / Real.Gamma ((N : ℝ) / 2)) ^ (α / (N : ℝ))) ^ (-(N : ℝ) / α))) ^
        (((N : ℝ) + α) / ((N : ℝ) * p)) :=
      Real.rpow_pos_of_pos (div_pos (mul_pos (pow_pos hCR_pos N) hA₁_pos) (mul_pos hθ_pos hd_pos)) _
    have hdiv := hM₁_rate.div hM₂_rate hlim_pos.ne'
    rw [div_self hlim_pos.ne'] at hdiv
    refine hdiv.congr' (Eventually.of_forall fun j => ?_)
    have hδ_pow_ne : (q j - r) ^ (((N : ℝ) + α) / ((N : ℝ) * p)) ≠ 0 :=
      (Real.rpow_pos_of_pos (sub_pos.mpr (hqr j)) _).ne'
    exact mul_div_mul_right (M₁ j) (M₂ j) hδ_pow_ne

/-! ### Part 3: Upper-Branch Scalar Analysis & Cauchy MVT -/

noncomputable def scaledBoundary (p q μ s : ℝ) : ℝ :=
  μ * s ^ (2 - p) + s ^ (q - p)

noncomputable def scaledJump (p q μ : ℝ) : ℝ :=
  (q * (p - 2) / (2 * (q - p)) * μ) ^ (1 / (q - 2))

lemma scaledJump_pos {p q μ : ℝ} (hp : 2 < p) (hpq : p < q) (hμ : 0 < μ) :
    0 < scaledJump p q μ := by
  unfold scaledJump
  exact Real.rpow_pos_of_pos
    (mul_pos (div_pos (mul_pos (by linarith) (by linarith)) (mul_pos two_pos (by linarith))) hμ) _

lemma scaledJump_eq_div {p q M : ℝ} (hp : 2 < p) (hpq : p < q) (hM : 0 < M) :
    scaledJump p q (M ^ (2 - q)) = TfcTf000.BoundaryScalar.jumpValue p q / M := by
  unfold scaledJump TfcTf000.BoundaryScalar.jumpValue
  have h1 : 0 < q * (p - 2) / (2 * (q - p)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos two_pos (by linarith))
  have h2 : (M ^ (2 - q)) ^ (1 / (q - 2)) = M⁻¹ := by
    rw [← Real.rpow_mul hM.le]
    have hexp : (2 - q) * (1 / (q - 2)) = -1 := by
      have hne : q - 2 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hexp, Real.rpow_neg_one]
  rw [Real.mul_rpow h1.le (Real.rpow_nonneg hM.le _), h2, ← div_eq_mul_inv]

lemma scaledBoundary_eq_rescaled {p q M s : ℝ} (hM : 0 < M) (hs : 0 < s) :
    scaledBoundary p q (M ^ (2 - q)) s =
      M ^ (p - q) * TfcTf000.BoundaryScalar.boundaryNonlinearity p q (M * s) := by
  unfold scaledBoundary TfcTf000.BoundaryScalar.boundaryNonlinearity
  rw [Real.mul_rpow hM.le hs.le, Real.mul_rpow hM.le hs.le, mul_add]
  have h1 : M ^ (p - q) * (M ^ (2 - p) * s ^ (2 - p)) = M ^ (2 - q) * s ^ (2 - p) := by
    rw [← mul_assoc, ← Real.rpow_add hM]; congr 2; ring
  have h2 : M ^ (p - q) * (M ^ (q - p) * s ^ (q - p)) = s ^ (q - p) := by
    rw [← mul_assoc, ← Real.rpow_add hM, show p - q + (q - p) = 0 by ring, Real.rpow_zero, one_mul]
  rw [h1, h2]

lemma scaledBoundary_hasDerivAt {p q μ s : ℝ} (hs : 0 < s) :
    HasDerivAt (scaledBoundary p q μ)
      (s ^ (1 - p) * ((q - p) * s ^ (q - 2) - (p - 2) * μ)) s := by
  unfold scaledBoundary
  have h1 : HasDerivAt (fun x : ℝ => μ * x ^ (2 - p)) (μ * ((2 - p) * s ^ ((2 - p) - 1))) s :=
    (Real.hasDerivAt_rpow_const (p := 2 - p) (Or.inl hs.ne')).const_mul μ
  have h2 : HasDerivAt (fun x : ℝ => x ^ (q - p)) ((q - p) * s ^ ((q - p) - 1)) s :=
    Real.hasDerivAt_rpow_const (p := q - p) (Or.inl hs.ne')
  convert h1.add h2 using 1
  rw [show (2 - p) - 1 = 1 - p by ring,
    show (q - p) - 1 = (1 - p) + (q - 2) by ring, Real.rpow_add hs]
  ring

lemma scaledBoundary_deriv_lower {p q μ s : ℝ} (hp : 2 < p) (hpq : p < q) (hμ : 0 < μ)
    (hs : scaledJump p q μ ≤ s) :
    ((q - 2) / q) * (q - p) * s ^ (q - p - 1) ≤
      s ^ (1 - p) * ((q - p) * s ^ (q - 2) - (p - 2) * μ) := by
  have hs_pos : 0 < s := (scaledJump_pos hp hpq hμ).trans_le hs
  have hq2 : 0 < q - 2 := by linarith
  have hpow : scaledJump p q μ ^ (q - 2) = q * (p - 2) / (2 * (q - p)) * μ := by
    have hnn : 0 ≤ q * (p - 2) / (2 * (q - p)) * μ :=
      mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg two_pos.le (by linarith))) hμ.le
    unfold scaledJump
    rw [← Real.rpow_mul hnn, one_div_mul_cancel hq2.ne', Real.rpow_one]
  have hge : q * (p - 2) / (2 * (q - p)) * μ ≤ s ^ (q - 2) := by
    rw [← hpow]
    exact Real.rpow_le_rpow (scaledJump_pos hp hpq hμ).le hs hq2.le
  have hmul : (q / 2) * ((p - 2) * μ) ≤ (q - p) * s ^ (q - 2) := by
    have h1 := mul_le_mul_of_nonneg_left hge (show 0 ≤ q - p by linarith)
    have h2 : (q - p) * (q * (p - 2) / (2 * (q - p)) * μ) = (q / 2) * ((p - 2) * μ) := by
      have hne : q - p ≠ 0 := by linarith
      field_simp [hne]
    linarith
  have hinner : ((q - 2) / q) * ((q - p) * s ^ (q - 2)) ≤ (q - p) * s ^ (q - 2) - (p - 2) * μ := by
    have hq_pos : 0 < q := by linarith
    have hmu_le : (p - 2) * μ ≤ (2 / q) * ((q - p) * s ^ (q - 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq_pos]
      linarith
    have hrew : (q - 2) / q * ((q - p) * s ^ (q - 2)) =
        (q - p) * s ^ (q - 2) - (2 / q) * ((q - p) * s ^ (q - 2)) := by
      field_simp [hq_pos.ne']
    linarith
  have hcomb : s ^ (1 - p) * s ^ (q - 2) = s ^ (q - p - 1) := by
    rw [← Real.rpow_add hs_pos]; congr 1; ring
  calc ((q - 2) / q) * (q - p) * s ^ (q - p - 1)
      = s ^ (1 - p) * (((q - 2) / q) * ((q - p) * s ^ (q - 2))) := by rw [← hcomb]; ring
    _ ≤ s ^ (1 - p) * ((q - p) * s ^ (q - 2) - (p - 2) * μ) :=
        mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hs_pos.le _)

lemma scaledBoundary_le_rpow {p q μ s : ℝ} (hp : 2 < p) (hpq : p < q) (hμ : 0 < μ)
    (hs : scaledJump p q μ ≤ s) :
    scaledBoundary p q μ s ≤ (1 + 2 * (q - p) / (q * (p - 2))) * s ^ (q - p) := by
  have hs_pos : 0 < s := (scaledJump_pos hp hpq hμ).trans_le hs
  have hq2 : 0 < q - 2 := by linarith
  have hpow : scaledJump p q μ ^ (q - 2) = q * (p - 2) / (2 * (q - p)) * μ := by
    have hnn : 0 ≤ q * (p - 2) / (2 * (q - p)) * μ :=
      mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg two_pos.le (by linarith))) hμ.le
    unfold scaledJump
    rw [← Real.rpow_mul hnn, one_div_mul_cancel hq2.ne', Real.rpow_one]
  have hge : q * (p - 2) / (2 * (q - p)) * μ ≤ s ^ (q - 2) := by
    rw [← hpow]
    exact Real.rpow_le_rpow (scaledJump_pos hp hpq hμ).le hs hq2.le
  have hμ_le : μ ≤ 2 * (q - p) / (q * (p - 2)) * s ^ (q - 2) := by
    have hcoeff_nn : 0 ≤ 2 * (q - p) / (q * (p - 2)) :=
      div_nonneg (mul_nonneg two_pos.le (by linarith)) (mul_nonneg (by linarith) (by linarith))
    have h1 := mul_le_mul_of_nonneg_left hge hcoeff_nn
    have hcancel : 2 * (q - p) / (q * (p - 2)) * (q * (p - 2) / (2 * (q - p)) * μ) = μ := by
      have hne1 : q ≠ 0 := by linarith
      have hne2 : p - 2 ≠ 0 := by linarith
      have hne3 : q - p ≠ 0 := by linarith
      field_simp [hne1, hne2, hne3]
    linarith
  have hcomb : s ^ (q - 2) * s ^ (2 - p) = s ^ (q - p) := by
    rw [← Real.rpow_add hs_pos]; congr 1; ring
  unfold scaledBoundary
  calc μ * s ^ (2 - p) + s ^ (q - p)
      ≤ (2 * (q - p) / (q * (p - 2)) * s ^ (q - 2)) * s ^ (2 - p) + s ^ (q - p) := by
        gcongr
    _ = 2 * (q - p) / (q * (p - 2)) * (s ^ (q - 2) * s ^ (2 - p)) + s ^ (q - p) := by ring
    _ = (1 + 2 * (q - p) / (q * (p - 2))) * s ^ (q - p) := by rw [hcomb]; ring

lemma scaledBoundary_strictMono {p q μ : ℝ} (hp : 2 < p) (hpq : p < q) (hμ : 0 < μ) :
    StrictMonoOn (scaledBoundary p q μ) (Set.Ici (scaledJump p q μ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · intro x hx
    exact (scaledBoundary_hasDerivAt ((scaledJump_pos hp hpq hμ).trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    have hle : scaledJump p q μ ≤ x := interior_subset hx
    have hx_pos : 0 < x := (scaledJump_pos hp hpq hμ).trans_le hle
    rw [(scaledBoundary_hasDerivAt hx_pos).deriv]
    have hlb := scaledBoundary_deriv_lower hp hpq hμ hle
    have hpos : 0 < ((q - 2) / q) * (q - p) * x ^ (q - p - 1) :=
      mul_pos (mul_pos (div_pos (by linarith) (by linarith)) (by linarith))
        (Real.rpow_pos_of_pos hx_pos _)
    exact hpos.trans_le hlb

lemma upper_branch_cauchy_mvt {p q μ k s₁ s₂ : ℝ}
    (hp : 2 < p) (hpq : p < q) (hμ : 0 < μ) (hk : 0 < k)
    (hs₁ : scaledJump p q μ ≤ s₁) (hs₂ : scaledJump p q μ ≤ s₂) :
    ∃ ξ ∈ Set.Icc (min s₁ s₂) (max s₁ s₂),
      let W := k * ξ ^ (p + k - 2) / ((q - p) * ξ ^ (q - 2) - (p - 2) * μ)
      0 < W ∧
      s₁ ^ k - s₂ ^ k = W * (scaledBoundary p q μ s₁ - scaledBoundary p q μ s₂) ∧
      W ≤ (k * q / ((q - 2) * (q - p))) * ξ ^ (p + k - q) := by
  have hweight_props : ∀ ξ : ℝ, scaledJump p q μ ≤ ξ →
      let W := k * ξ ^ (p + k - 2) / ((q - p) * ξ ^ (q - 2) - (p - 2) * μ)
      0 < W ∧
      W = k * ξ ^ (k - 1) / (ξ ^ (1 - p) * ((q - p) * ξ ^ (q - 2) - (p - 2) * μ)) ∧
      W ≤ (k * q / ((q - 2) * (q - p))) * ξ ^ (p + k - q) := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := (scaledJump_pos hp hpq hμ).trans_le hξ
    have hdl := scaledBoundary_deriv_lower hp hpq hμ hξ
    have hlb_pos : 0 < ((q - 2) / q) * (q - p) * ξ ^ (q - p - 1) :=
      mul_pos (mul_pos (div_pos (by linarith) (by linarith)) (by linarith))
        (Real.rpow_pos_of_pos hξ_pos _)
    have hd_pos : 0 < ξ ^ (1 - p) * ((q - p) * ξ ^ (q - 2) - (p - 2) * μ) := hlb_pos.trans_le hdl
    have hden_pos : 0 < (q - p) * ξ ^ (q - 2) - (p - 2) * μ :=
      pos_of_mul_pos_right hd_pos (Real.rpow_nonneg hξ_pos.le _)
    have heq_W : k * ξ ^ (p + k - 2) / ((q - p) * ξ ^ (q - 2) - (p - 2) * μ) =
        k * ξ ^ (k - 1) / (ξ ^ (1 - p) * ((q - p) * ξ ^ (q - 2) - (p - 2) * μ)) := by
      have hpow : ξ ^ (k - 1) = ξ ^ (1 - p) * ξ ^ (p + k - 2) := by
        rw [← Real.rpow_add hξ_pos]; congr 1; ring
      rw [hpow, show k * (ξ ^ (1 - p) * ξ ^ (p + k - 2)) = ξ ^ (1 - p) * (k * ξ ^ (p + k - 2)) by ring,
        mul_div_mul_left _ _ (Real.rpow_pos_of_pos hξ_pos _).ne']
    refine ⟨div_pos (mul_pos hk (Real.rpow_pos_of_pos hξ_pos _)) hden_pos, heq_W, ?_⟩
    rw [heq_W]
    have hdiv_le : k * ξ ^ (k - 1) / (ξ ^ (1 - p) * ((q - p) * ξ ^ (q - 2) - (p - 2) * μ)) ≤
        k * ξ ^ (k - 1) / (((q - 2) / q) * (q - p) * ξ ^ (q - p - 1)) :=
      div_le_div_of_nonneg_left (mul_nonneg hk.le (Real.rpow_nonneg hξ_pos.le _)) hlb_pos hdl
    have hrew : k * ξ ^ (k - 1) / (((q - 2) / q) * (q - p) * ξ ^ (q - p - 1)) =
        (k * q / ((q - 2) * (q - p))) * ξ ^ (p + k - q) := by
      have hpow_div : ξ ^ (k - 1) / ξ ^ (q - p - 1) = ξ ^ (p + k - q) := by
        rw [← Real.rpow_sub hξ_pos]; congr 1; ring
      have hne1 : q ≠ 0 := by linarith
      have hne2 : q - 2 ≠ 0 := by linarith
      have hne3 : q - p ≠ 0 := by linarith
      calc k * ξ ^ (k - 1) / (((q - 2) / q) * (q - p) * ξ ^ (q - p - 1))
          = (k / (((q - 2) / q) * (q - p))) * (ξ ^ (k - 1) / ξ ^ (q - p - 1)) := by
            rw [div_mul_div_comm]
        _ = (k * q / ((q - 2) * (q - p))) * ξ ^ (p + k - q) := by
            rw [hpow_div]; congr 1; field_simp [hne1, hne2, hne3]
    exact hdiv_le.trans_eq hrew
  by_cases heq : s₁ = s₂
  · subst heq
    obtain ⟨hW_pos, _, hW_le⟩ := hweight_props s₁ hs₁
    exact ⟨s₁, ⟨by simp, by simp⟩, hW_pos, by simp, hW_le⟩
  · have hlt : min s₁ s₂ < max s₁ s₂ := by
      rcases lt_or_gt_of_ne heq with h | h
      · rwa [min_eq_left h.le, max_eq_right h.le]
      · rwa [min_eq_right h.le, max_eq_left h.le]
    have hmin_ge : scaledJump p q μ ≤ min s₁ s₂ := le_min hs₁ hs₂
    have hf_cont : ContinuousOn (fun x : ℝ => x ^ k) (Set.Icc (min s₁ s₂) (max s₁ s₂)) := by
      intro x hx
      have hx_pos : 0 < x := (scaledJump_pos hp hpq hμ).trans_le (hmin_ge.trans hx.1)
      exact (Real.continuousAt_rpow_const x k (Or.inl hx_pos.ne')).continuousWithinAt
    have hg_cont : ContinuousOn (scaledBoundary p q μ) (Set.Icc (min s₁ s₂) (max s₁ s₂)) := by
      intro x hx
      have hx_pos : 0 < x := (scaledJump_pos hp hpq hμ).trans_le (hmin_ge.trans hx.1)
      exact (scaledBoundary_hasDerivAt hx_pos).continuousAt.continuousWithinAt
    have hf_deriv : ∀ x ∈ Set.Ioo (min s₁ s₂) (max s₁ s₂),
        HasDerivAt (fun t : ℝ => t ^ k) (k * x ^ (k - 1)) x := by
      intro x hx
      have hx_pos : 0 < x := (scaledJump_pos hp hpq hμ).trans_le (hmin_ge.trans hx.1.le)
      exact Real.hasDerivAt_rpow_const (p := k) (Or.inl hx_pos.ne')
    have hg_deriv : ∀ x ∈ Set.Ioo (min s₁ s₂) (max s₁ s₂),
        HasDerivAt (scaledBoundary p q μ)
          (x ^ (1 - p) * ((q - p) * x ^ (q - 2) - (p - 2) * μ)) x := by
      intro x hx
      have hx_pos : 0 < x := (scaledJump_pos hp hpq hμ).trans_le (hmin_ge.trans hx.1.le)
      exact scaledBoundary_hasDerivAt hx_pos
    obtain ⟨ξ, hξ_mem, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (fun t : ℝ => t ^ k) (fun t : ℝ => k * t ^ (k - 1)) hlt hf_cont hf_deriv
      (scaledBoundary p q μ) (fun t : ℝ => t ^ (1 - p) * ((q - p) * t ^ (q - 2) - (p - 2) * μ))
      hg_cont hg_deriv
    have hξ_ge : scaledJump p q μ ≤ ξ := hmin_ge.trans hξ_mem.1.le
    obtain ⟨hW_pos, hW_eq, hW_le⟩ := hweight_props ξ hξ_ge
    refine ⟨ξ, ⟨hξ_mem.1.le, hξ_mem.2.le⟩, hW_pos, ?_, hW_le⟩
    have hd_ne : ξ ^ (1 - p) * ((q - p) * ξ ^ (q - 2) - (p - 2) * μ) ≠ 0 := by
      have hξ_pos : 0 < ξ := (scaledJump_pos hp hpq hμ).trans_le hξ_ge
      have hdl := scaledBoundary_deriv_lower hp hpq hμ hξ_ge
      have hlb_pos : 0 < ((q - 2) / q) * (q - p) * ξ ^ (q - p - 1) :=
        mul_pos (mul_pos (div_pos (by linarith) (by linarith)) (by linarith))
          (Real.rpow_pos_of_pos hξ_pos _)
      exact (hlb_pos.trans_le hdl).ne'
    have hmax_min : max s₁ s₂ ^ k - min s₁ s₂ ^ k =
        (k * ξ ^ (k - 1) / (ξ ^ (1 - p) * ((q - p) * ξ ^ (q - 2) - (p - 2) * μ))) *
          (scaledBoundary p q μ (max s₁ s₂) - scaledBoundary p q μ (min s₁ s₂)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hd_ne]
      linarith
    rw [hW_eq]
    rcases lt_or_gt_of_ne heq with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at hmax_min
      linarith
    · rw [min_eq_right h.le, max_eq_left h.le] at hmax_min
      exact hmax_min

/-! ### Part 4: Aligned Support-Ball Setup -/

structure AlignedData (N : ℕ) (α p : ℝ) (q : ℕ → ℝ) (u₁ u₂ : ℕ → EucP N → ℝ) where
  z₁ : ℕ → EucP N
  v₁ : ℕ → EucP N → ℝ
  R₁ : ℕ → ℝ
  z₂ : ℕ → EucP N
  v₂ : ℕ → EucP N → ℝ
  R₂ : ℕ → ℝ
  hW₁ : ∀ j, CriticalScale.CenteredWitness ⟨N, α, p, q j⟩ (u₁ j) (z₁ j) (v₁ j) (R₁ j)
  hW₂ : ∀ j, CriticalScale.CenteredWitness ⟨N, α, p, q j⟩ (u₂ j) (z₂ j) (v₂ j) (R₂ j)
  hM₁_pos : ∀ j, 0 < essSup (u₁ j) volume
  hM₂_pos : ∀ j, 0 < essSup (u₂ j) volume
  hM₁_top : Tendsto (fun j => essSup (u₁ j) volume) atTop atTop
  hM₂_top : Tendsto (fun j => essSup (u₂ j) volume) atTop atTop
  hM_ratio : Tendsto (fun j => essSup (u₁ j) volume / essSup (u₂ j) volume) atTop (𝓝 1)
  hR₁_lim : Tendsto (fun j => R₁ j * (essSup (u₁ j) volume) ^ (p / ((N : ℝ) + α))) atTop
    (𝓝 (CriticalScale.bubbleScale N α *
      (TF022B.edgeValue p (2 * (N : ℝ) * p / ((N : ℝ) + α))) ^ (-1 / ((N : ℝ) - α))))
  hR₂_lim : Tendsto (fun j => R₂ j * (essSup (u₂ j) volume) ^ (p / ((N : ℝ) + α))) atTop
    (𝓝 (CriticalScale.bubbleScale N α *
      (TF022B.edgeValue p (2 * (N : ℝ) * p / ((N : ℝ) + α))) ^ (-1 / ((N : ℝ) - α))))
  hlam_lim : Tendsto (fun j => R₂ j / R₁ j) atTop (𝓝 1)
  hrho_top : Tendsto (fun j => R₁ j / (essSup (u₁ j) volume) ^ ((q j - 2 * p) / α)) atTop atTop
  hlog₁ : Tendsto (fun j => (q j - 2 * (N : ℝ) * p / ((N : ℝ) + α)) *
      Real.log (essSup (u₁ j) volume)) atTop (𝓝 0)
  hmass_eq : ∀ j, TfcTf000.massL2 (v₁ j) = TfcTf000.massL2 (v₂ j)
  hdecay : ∃ β C : ℝ, (N : ℝ) < β ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ x : EucP N,
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p) / α)
    let lam := R₂ j / R₁ j
    let w₁ := fun y => v₁ j (ℓ₁ • y) / M₁
    let w₂ := fun y => v₂ j ((lam * ℓ₁) • y) / M₁
    let Φ₁ := fun y => TfcTf000.potential ⟨N, α, p, q j⟩ w₁ y
    let Φ₂ := fun y => lam ^ α * TfcTf000.potential ⟨N, α, p, q j⟩ w₂ y
    (w₁ x) ^ p ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) ∧
    (w₂ x) ^ p ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) ∧
    Φ₁ x ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2) ∧
    Φ₂ x ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2)
  hV₁_lim : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ x : EucP N,
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p) / α)
    let w₁ := fun y => v₁ j (ℓ₁ • y) / M₁
    (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) *
      |TfcTf000.potential ⟨N, α, p, q j⟩ w₁ x -
        (1 + ‖x‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2)| < e
  hV₂_lim : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ x : EucP N,
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p) / α)
    let lam := R₂ j / R₁ j
    let w₂ := fun y => v₂ j ((lam * ℓ₁) • y) / M₁
    (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) *
      |TfcTf000.potential ⟨N, α, p, q j⟩ w₂ x -
        (1 + ‖x‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2)| < e

private lemma bubbleV_weighted_dilate_tendsto {N : ℕ} {m a₀ : ℝ}
    (hm : 0 < m) (ha₀ : 0 < a₀) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 1)) :
    ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ x : EucP N,
      (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) *
        |(1 + ‖τ j • x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2) -
          (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)| < e := by
  intro e he
  let C₀ : ℝ := max 1 (a₀ ^ (2 : ℕ))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hratio_cont : Tendsto (fun t : ℝ => max (|t ^ (-m) - 1|) (|t ^ m - 1|)) (𝓝 1) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => |t ^ (-m) - 1|) (𝓝 1) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => |t ^ (-m) - 1|) 1 :=
        ((Real.continuousAt_rpow_const 1 (-m) (Or.inl one_ne_zero)).sub continuousAt_const).abs
      simpa using hc.tendsto
    have h2 : Tendsto (fun t : ℝ => |t ^ m - 1|) (𝓝 1) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => |t ^ m - 1|) 1 :=
        ((Real.continuousAt_rpow_const 1 m (Or.inl one_ne_zero)).sub continuousAt_const).abs
      simpa using hc.tendsto
    simpa using h1.max h2
  have hcomp := hratio_cont.comp hτ
  filter_upwards [hτ.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
    hcomp.eventually (Iio_mem_nhds (div_pos he (Real.rpow_pos_of_pos hC₀ (m / 2))))] with j hτ_pos hsmall x
  have hτ0 : 0 < τ j := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hτ_pos
  have hbr_le : 1 + ‖x‖ ^ (2 : ℕ) ≤ C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
    have h1 : 1 ≤ C₀ := le_max_left _ _
    have h2 : a₀ ^ (2 : ℕ) ≤ C₀ := le_max_right _ _
    rw [mul_add, mul_one]
    have h3 : ‖x‖ ^ (2 : ℕ) ≤ C₀ * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos ha₀), mul_comm C₀]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    linarith
  have hwt_v₀ : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2) ≤
      C₀ ^ (m / 2) := by
    calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)
        ≤ (C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (m / 2) *
            (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2) := by
          gcongr
      _ = C₀ ^ (m / 2) * ((1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) *
            (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)) := by
          rw [Real.mul_rpow hC₀.le (by positivity)]; ring
      _ = C₀ ^ (m / 2) := by
          rw [← Real.rpow_add (by positivity), show m / 2 + -m / 2 = 0 by ring, Real.rpow_zero, mul_one]
  let A : ℝ := 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)
  let B : ℝ := 1 + ‖τ j • x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB_eq : B = 1 + (τ j) ^ (2 : ℕ) * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg hτ0.le, mul_pow, mul_div_assoc]
  have hratio_bd : min 1 ((τ j) ^ (2 : ℕ)) ≤ B / A ∧ B / A ≤ max 1 ((τ j) ^ (2 : ℕ)) := by
    rw [le_div_iff₀ hA_pos, div_le_iff₀ hA_pos, hB_eq]
    dsimp only [A]
    constructor
    · rw [mul_add, mul_one]
      exact add_le_add (min_le_left _ _)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    · rw [mul_add, mul_one]
      exact add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hdiff_factor : |B ^ (-m / 2) - A ^ (-m / 2)| = |(B / A) ^ (-m / 2) - 1| * A ^ (-m / 2) := by
    calc |B ^ (-m / 2) - A ^ (-m / 2)|
        = |((B / A) ^ (-m / 2) - 1) * A ^ (-m / 2)| := by
          congr 1
          rw [Real.div_rpow hB_pos.le hA_pos.le, sub_mul,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos hA_pos _).ne', one_mul]
      _ = |(B / A) ^ (-m / 2) - 1| * A ^ (-m / 2) := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hA_pos _)]
  have hrpow_err : |(B / A) ^ (-m / 2) - 1| ≤ max (|(τ j) ^ (-m) - 1|) (|(τ j) ^ m - 1|) := by
    have hτ2_pow : ((τ j) ^ (2 : ℕ)) ^ (-m / 2) = (τ j) ^ (-m) := by
      rw [← Real.rpow_natCast (τ j) 2, ← Real.rpow_mul hτ0.le]; congr 1; ring
    rcases le_total (τ j) 1 with hτ_le | hτ_ge
    · have hτ2_le : (τ j) ^ (2 : ℕ) ≤ 1 := by nlinarith
      have hlo : (τ j) ^ (2 : ℕ) ≤ B / A := by
        have := hratio_bd.1; rwa [min_eq_right hτ2_le] at this
      have hhi : B / A ≤ 1 := by
        have := hratio_bd.2; rwa [max_eq_left hτ2_le] at this
      have h1 : 1 ≤ (B / A) ^ (-m / 2) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hB_pos hA_pos) hhi (by linarith)
      have h2 : (B / A) ^ (-m / 2) ≤ (τ j) ^ (-m) := by
        rw [← hτ2_pow]
        exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hτ0) hlo (by linarith)
      have h3 : 1 ≤ (τ j) ^ (-m) := h1.trans h2
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      exact (sub_le_sub_right h2 1).trans ((le_abs_self _).trans (le_max_left _ _))
    · have hτ2_ge : 1 ≤ (τ j) ^ (2 : ℕ) := by nlinarith
      have hlo : 1 ≤ B / A := by
        have := hratio_bd.1; rwa [min_eq_left hτ2_ge] at this
      have hhi : B / A ≤ (τ j) ^ (2 : ℕ) := by
        have := hratio_bd.2; rwa [max_eq_right hτ2_ge] at this
      have h1 : (B / A) ^ (-m / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlo (by linarith)
      have h2 : (τ j) ^ (-m) ≤ (B / A) ^ (-m / 2) := by
        rw [← hτ2_pow]
        exact Real.rpow_le_rpow_of_nonpos (div_pos hB_pos hA_pos) hhi (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
      have h3 : 1 - (B / A) ^ (-m / 2) ≤ 1 - (τ j) ^ (-m) := by linarith
      have h4 : 1 - (τ j) ^ (-m) = |(τ j) ^ (-m) - 1| := by
        rw [abs_of_nonpos (by linarith : (τ j) ^ (-m) - 1 ≤ 0)]; ring
      exact h3.trans (h4.le.trans (le_max_left _ _))
  calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |B ^ (-m / 2) - A ^ (-m / 2)|
      = |(B / A) ^ (-m / 2) - 1| * ((1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * A ^ (-m / 2)) := by
        rw [hdiff_factor]; ring
    _ ≤ max (|(τ j) ^ (-m) - 1|) (|(τ j) ^ m - 1|) * C₀ ^ (m / 2) :=
        mul_le_mul hrpow_err hwt_v₀ (by positivity) (le_trans (abs_nonneg _) (le_max_left _ _))
    _ < (e / C₀ ^ (m / 2)) * C₀ ^ (m / 2) :=
        mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hC₀ (m / 2))
    _ = e := div_mul_cancel₀ e (Real.rpow_pos_of_pos hC₀ (m / 2)).ne'

set_option maxHeartbeats 800000 in
theorem build_alignedData {N : ℕ} {α p : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ)) (hp : 2 < p)
    {q : ℕ → ℝ} {u₁ u₂ : ℕ → EucP N → ℝ}
    (hq_anti : Antitone q)
    (hqr : ∀ j, 2 * (N : ℝ) * p / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (2 * (N : ℝ) * p / ((N : ℝ) + α))))
    (hu₁ : ∀ j, HardCap.frozenGround N α p (q j) (u₁ j))
    (hu₂ : ∀ j, HardCap.frozenGround N α p (q j) (u₂ j)) :
    Nonempty (AlignedData N α p q u₁ u₂) := by
  let r := 2 * (N : ℝ) * p / ((N : ℝ) + α)
  let m := (N : ℝ) - α
  let a₀ := CriticalScale.bubbleScale N α
  let CR := a₀ * (TF022B.edgeValue p r) ^ (-1 / m)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hαN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hm_pos : 0 < m := sub_pos.mpr hαN
  have hNa_pos : 0 < (N : ℝ) + α := by linarith
  have hpr : p < r := by dsimp only [r]; rw [lt_div_iff₀ hNa_pos]; nlinarith
  have hCgam_pos : 0 < Real.Gamma (m / 2) / ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith)))
  have ha₀_pos : 0 < a₀ := Real.rpow_pos_of_pos hCgam_pos _
  have hCR_pos : 0 < CR := mul_pos ha₀_pos (Real.rpow_pos_of_pos (TF022B.edgeValue_pos hp hpr) _)
  have hgs₁ : ∀ j, TfcTf000.IsGroundState ⟨N, α, p, q j⟩ (u₁ j) := fun j =>
    CriticalScale.from_frozen_one hN hα0 hαn
      (by have : α / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hαN; linarith) (hqr j) (hu₁ j)
  have hgs₂ : ∀ j, TfcTf000.IsGroundState ⟨N, α, p, q j⟩ (u₂ j) := fun j =>
    CriticalScale.from_frozen_one hN hα0 hαn
      (by have : α / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hαN; linarith) (hqr j) (hu₂ j)
  choose z₁ v₁ R₁ hW₁ using fun j => CriticalScale.exists_centeredWitness (hgs₁ j) hp
  choose z₂ v₂ R₂ hW₂ using fun j => CriticalScale.exists_centeredWitness (hgs₂ j) hp
  have hM₁_pos : ∀ j, 0 < essSup (u₁ j) volume := fun j => (CriticalScale.peak_ae_bound (hgs₁ j)).2
  have hM₂_pos : ∀ j, 0 < essSup (u₂ j) volume := fun j => (CriticalScale.peak_ae_bound (hgs₂ j)).2
  obtain ⟨_, hM₁_top, _, _, hrho_top, _⟩ :=
    CriticalScale.fixed_profile_compact hN hα0 hαn hp hq_lim hqr hu₁ z₁ v₁ R₁ hW₁
  have hlog₁ : Tendsto (fun j => (q j - 2 * (N : ℝ) * p / ((N : ℝ) + α)) *
      Real.log (essSup (u₁ j) volume)) atTop (𝓝 0) :=
    CriticalScale.frozen_log_limit hN hα0 hαn hp hq_lim hqr hu₁
  obtain ⟨_, hM₂_top, _, _, _, _⟩ :=
    CriticalScale.fixed_profile_compact hN hα0 hαn hp hq_lim hqr hu₂ z₂ v₂ R₂ hW₂
  have hM_ratio := peak_ratio_tendsto_one hN hα0 hαn hp hq_anti hqr hq_lim hu₁ hu₂
  -- Extract Tf022Part02 for both u₁ and u₂, then identify their centered witnesses via centered_ball_unique
  have hP2₁ := Conjectures.Tfc.Tf022Part02 N α p hN hα0 hαn hp q u₁ hq_anti hqr hq_lim hu₁
  have hP2₂ := Conjectures.Tfc.Tf022Part02 N α p hN hα0 hαn hp q u₂ hq_anti hqr hq_lim hu₂
  dsimp only at hP2₁ hP2₂
  obtain ⟨z₁', v₁', R₁', hv₁', _, hdec₁, _, hR₁_lim', _, hV₁_lim'⟩ := hP2₁
  obtain ⟨z₂', v₂', R₂', hv₂', _, hdec₂, _, hR₂_lim', _, hV₂_lim'⟩ := hP2₂
  have huniq₁ : ∀ j, z₁ j = z₁' j ∧ R₁ j = R₁' j ∧ v₁ j =ᵐ[volume] v₁' j := fun j =>
    centered_ball_unique hN (hW₁ j).1 (hW₁ j).2.2.2.1 (hW₁ j).2.2.2.2.1 (hW₁ j).2.2.2.2.2.1
      (hv₁' j).1 (hv₁' j).2.2.2.1 (hv₁' j).2.2.2.2.1 (hv₁' j).2.2.2.2.2
  have huniq₂ : ∀ j, z₂ j = z₂' j ∧ R₂ j = R₂' j ∧ v₂ j =ᵐ[volume] v₂' j := fun j =>
    centered_ball_unique hN (hW₂ j).1 (hW₂ j).2.2.2.1 (hW₂ j).2.2.2.2.1 (hW₂ j).2.2.2.2.2.1
      (hv₂' j).1 (hv₂' j).2.2.2.1 (hv₂' j).2.2.2.2.1 (hv₂' j).2.2.2.2.2
  have hR₁_eq : R₁ = R₁' := funext fun j => (huniq₁ j).2.1
  have hR₂_eq : R₂ = R₂' := funext fun j => (huniq₂ j).2.1
  have hR₁_lim : Tendsto (fun j => R₁ j * (essSup (u₁ j) volume) ^ (p / ((N : ℝ) + α))) atTop (𝓝 CR) := by
    simpa [hR₁_eq, CR, a₀, CriticalScale.bubbleScale, TF022B.edgeValue, m, r] using hR₁_lim'
  have hR₂_lim : Tendsto (fun j => R₂ j * (essSup (u₂ j) volume) ^ (p / ((N : ℝ) + α))) atTop (𝓝 CR) := by
    simpa [hR₂_eq, CR, a₀, CriticalScale.bubbleScale, TF022B.edgeValue, m, r] using hR₂_lim'
  have hlam_lim : Tendsto (fun j => R₂ j / R₁ j) atTop (𝓝 1) := by
    have hdiv := hR₂_lim.div hR₁_lim hCR_pos.ne'
    rw [div_self hCR_pos.ne'] at hdiv
    have hM_pow : Tendsto (fun j => (essSup (u₁ j) volume / essSup (u₂ j) volume) ^ (p / ((N : ℝ) + α)))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 (p / ((N : ℝ) + α)) (Or.inl one_ne_zero)).tendsto.comp hM_ratio
    have hprod := hdiv.mul hM_pow
    rw [mul_one] at hprod
    refine hprod.congr' (Eventually.of_forall fun j => ?_)
    dsimp only [Pi.mul_apply, Pi.div_apply]
    rw [Real.div_rpow (hM₁_pos j).le (hM₂_pos j).le]
    have h1 : (essSup (u₁ j) volume) ^ (p / ((N : ℝ) + α)) ≠ 0 := (Real.rpow_pos_of_pos (hM₁_pos j) _).ne'
    have h2 : (essSup (u₂ j) volume) ^ (p / ((N : ℝ) + α)) ≠ 0 := (Real.rpow_pos_of_pos (hM₂_pos j) _).ne'
    field_simp [h1, h2]
  have hmass_eq : ∀ j, TfcTf000.massL2 (v₁ j) = TfcTf000.massL2 (v₂ j) := fun j =>
    (hW₁ j).2.2.2.2.2.2.1.common_massL2 (hW₂ j).2.2.2.2.2.2.1
  -- Show v₁ j = v₁' j on every non-origin point? Even better, their potentials coincide EVERYWHERE,
  -- and their radial antitone values agree a.e., so for radial antitone functions, v₁ j x ≤ v₁' j (x/2) ...
  -- Actually for `w₁ x^p ≤ C (1+‖x‖^2)^(-β/2)`, since both `v₁ j` and `v₁' j` are radial antitone and a.e. equal,
  -- wait: `v₁ j` and `v₁' j` are BOTH antitone radial functions that are a.e. equal!
  -- Any two antitone functions f, g on [0, ∞) that agree a.e. satisfy for all x, f x ≤ g (x/2)? Even better:
  -- on (0, R), f and g are continuous (via T24.row + continuous potential? Or just f (r) = lim_{s→r⁻} ...)!
  -- Even simpler: by `huniq₁`, `v₁ j =ᵐ v₁' j`, so `potential (v₁ j) = potential (v₁' j)` EVERYWHERE!
  -- And for ANY `0 < ‖x‖ < R₁ j`, `v₁ j x` and `v₁' j x` BOTH satisfy... wait, `v₁' j` comes from Tf022Part02 which
  -- doesn't expose `T24.row` directly; we ONLY need `v₁ j x ≤ C' (1 + ‖x‖^2)^(-β/2)` pointwise!
  -- For any radial antitone `f` and `g` with `f ‖x‖ =ᵐ g ‖x‖`, for EVERY `x : EucP N`,
  -- `f ‖x‖ ≤ g (‖x‖ / 2)` (because `{y | ‖x‖/2 < ‖y‖ < ‖x‖}` has positive measure, so pick `y` there with `f ‖y‖ = g ‖y‖`,
  -- then `f ‖x‖ ≤ f ‖y‖ = g ‖y‖ ≤ g (‖x‖/2)`!!).
  -- AND for `x = 0`, `v₁ j 0 = M₁ j = v₁' j 0`!
  have hrad_le_half : ∀ {f g : EucP N → ℝ},
      (∃ fr : ℝ → ℝ, AntitoneOn fr (Set.Ici 0) ∧ ∀ x, f x = fr ‖x‖) →
      (∃ gr : ℝ → ℝ, AntitoneOn gr (Set.Ici 0) ∧ ∀ x, g x = gr ‖x‖) →
      f 0 = g 0 → f =ᵐ[volume] g → ∀ x : EucP N, f x ≤ g (((1 : ℝ) / 2) • x) := by
    intro f g ⟨fr, hfr, hfeq⟩ ⟨gr, hgr, hgeq⟩ h0 hae x
    by_cases hx : x = 0
    · subst hx; simp [h0]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let A : Set (EucP N) := Metric.ball (0 : EucP N) ‖x‖ ∩ (Metric.closedBall (0 : EucP N) (‖x‖ / 2))ᶜ
      have hA_open : IsOpen A := Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl
      have hA_ne : A.Nonempty := by
        refine ⟨((3 : ℝ) / 4) • x, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
        · rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (by norm_num), not_le]; linarith
      have hA_pos : 0 < volume A := hA_open.measure_pos volume hA_ne
      have hex : ∃ y ∈ A, f y = g y := by
        by_contra hall
        push Not at hall
        have hzero : volume A = 0 := measure_mono_null (fun y hy => hall y hy) (ae_iff.mp hae)
        exact hA_pos.ne' hzero
      obtain ⟨y, hyA, hyeq⟩ := hex
      have hy_lt : ‖y‖ < ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hyA.1
      have hy_gt : ‖x‖ / 2 < ‖y‖ := by
        have := hyA.2
        rwa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at this
      have hhalf : ‖((1 : ℝ) / 2) • x‖ = ‖x‖ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
      rw [hfeq x, hgeq (((1 : ℝ) / 2) • x), hhalf]
      calc fr ‖x‖ ≤ fr ‖y‖ := hfr (norm_nonneg y) (norm_nonneg x) hy_lt.le
        _ = f y := (hfeq y).symm
        _ = g y := hyeq
        _ = gr ‖y‖ := hgeq y
        _ ≤ gr (‖x‖ / 2) := hgr (div_nonneg (norm_nonneg x) two_pos.le) (norm_nonneg y) hy_gt.le
  -- Auxiliary: potential of `w₁` equals `v` from Tf022Part02, and similarly for `w̃₂`
  have hker_eq : ∀ z : EucP N,
      (if z = 0 then (0 : ℝ) else
        Real.Gamma (m / 2) / (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) * ‖z‖ ^ (-m)) =
      TfcTf000.rieszKernel N α z := fun z => by
    unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin TfcTf000.rieszConstant
    simp only [m, neg_sub]
  have hpot₁_eq : ∀ j x,
      TfcTf000.potential ⟨N, α, p, q j⟩ (fun y => v₁ j ((essSup (u₁ j) volume) ^ ((q j - 2 * p) / α) • y) /
        essSup (u₁ j) volume) x =
      ∫ y : EucP N, (if x - y = 0 then (0 : ℝ) else
        Real.Gamma (m / 2) / (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) * ‖x - y‖ ^ (-m)) *
        (v₁' j ((essSup (u₁ j) volume) ^ ((q j - 2 * p) / α) • y) / essSup (u₁ j) volume) ^ p := by
    intro j x
    let M := essSup (u₁ j) volume
    let ℓ := M ^ ((q j - 2 * p) / α)
    have hℓ_pos : 0 < ℓ := Real.rpow_pos_of_pos (hM₁_pos j) _
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (EucP N)) hℓ_pos.ne'
    unfold TfcTf000.potential TfcTf000.lebesgue TfcTf000.absPow
    refine integral_congr_ae ?_
    filter_upwards [hqmp.ae (huniq₁ j).2.2] with y hy
    rw [hker_eq (x - y), hy]
    have hnn : 0 ≤ v₁' j (ℓ • y) := by
      rcases lt_or_ge ‖ℓ • y‖ (R₁' j) with hlt | hge
      · exact ((hv₁' j).2.2.2.2.1 _ hlt).le
      · rw [(hv₁' j).2.2.2.2.2 _ hge]
    rw [abs_of_nonneg (div_nonneg hnn (hM₁_pos j).le)]
  have hV₁_lim : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ x : EucP N,
      let M₁ := essSup (u₁ j) volume
      let ℓ₁ := M₁ ^ ((q j - 2 * p) / α)
      let w₁ := fun y => v₁ j (ℓ₁ • y) / M₁
      (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) *
        |TfcTf000.potential ⟨N, α, p, q j⟩ w₁ x - (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)| < e := by
    intro e he
    filter_upwards [hV₁_lim' e he] with j hj x
    dsimp only
    rw [hpot₁_eq j x]
    exact hj x
  -- Now relate `w₂(x) = v₂((lam * ℓ₁) • x) / M₁` to `w̃₂(y) = v₂'(ℓ₂ • y) / M₂` via τ_j = lam * ℓ₁ / ℓ₂ → 1
  let τ : ℕ → ℝ := fun j =>
    (R₂ j / R₁ j) * (essSup (u₁ j) volume) ^ ((q j - 2 * p) / α) /
      (essSup (u₂ j) volume) ^ ((q j - 2 * p) / α)
  have hτ_pos : ∀ j, 0 < τ j := fun j =>
    div_pos (mul_pos (div_pos (hW₂ j).2.2.2.1 (hW₁ j).2.2.2.1)
      (Real.rpow_pos_of_pos (hM₁_pos j) _)) (Real.rpow_pos_of_pos (hM₂_pos j) _)
  have hτ_lim : Tendsto τ atTop (𝓝 1) := by
    have hexp_lim : Tendsto (fun j => (q j - 2 * p) / α) atTop (𝓝 ((r - 2 * p) / α)) :=
      (hq_lim.sub tendsto_const_nhds).div_const α
    have hpow_lim : Tendsto (fun j => (essSup (u₁ j) volume / essSup (u₂ j) volume) ^ ((q j - 2 * p) / α))
        atTop (𝓝 1) := by
      have h1 := Filter.Tendsto.rpow hM_ratio hexp_lim (Or.inl one_ne_zero)
      simpa using h1
    have hprod := hlam_lim.mul hpow_lim
    rw [mul_one] at hprod
    refine hprod.congr' (Eventually.of_forall fun j => ?_)
    dsimp only [τ]
    rw [Real.div_rpow (hM₁_pos j).le (hM₂_pos j).le, mul_div_assoc]
  have hpot₂_rel : ∀ j x,
      let M₁ := essSup (u₁ j) volume
      let M₂ := essSup (u₂ j) volume
      let ℓ₁ := M₁ ^ ((q j - 2 * p) / α)
      let ℓ₂ := M₂ ^ ((q j - 2 * p) / α)
      let lam := R₂ j / R₁ j
      let w₂ := fun y => v₂ j ((lam * ℓ₁) • y) / M₁
      TfcTf000.potential ⟨N, α, p, q j⟩ w₂ x =
        lam ^ (-α) * (M₂ / M₁) ^ (q j - p) *
          (∫ y : EucP N, (if τ j • x - y = 0 then (0 : ℝ) else
            Real.Gamma (m / 2) / (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
              ‖τ j • x - y‖ ^ (-m)) * (v₂' j (ℓ₂ • y) / M₂) ^ p) := by
    intro j x
    let M₁ := essSup (u₁ j) volume
    let M₂ := essSup (u₂ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p) / α)
    let ℓ₂ := M₂ ^ ((q j - 2 * p) / α)
    let lam := R₂ j / R₁ j
    have hℓ₁ : 0 < ℓ₁ := Real.rpow_pos_of_pos (hM₁_pos j) _
    have hℓ₂ : 0 < ℓ₂ := Real.rpow_pos_of_pos (hM₂_pos j) _
    have hlam : 0 < lam := div_pos (hW₂ j).2.2.2.1 (hW₁ j).2.2.2.1
    have hpot_v₂ : TfcTf000.potential ⟨N, α, p, q j⟩ (fun y => v₂ j ((lam * ℓ₁) • y) / M₁) x =
        M₁ ^ (-p) * (lam * ℓ₁) ^ (-α) * TfcTf000.potential ⟨N, α, p, q j⟩ (v₂ j) ((lam * ℓ₁) • x) :=
      CriticalScale.scaled_potential ⟨N, α, p, q j⟩ (v₂ j) (hM₁_pos j) (mul_pos hlam hℓ₁) x
    have hpot_v₂' : TfcTf000.potential ⟨N, α, p, q j⟩ (fun y => v₂ j (ℓ₂ • y) / M₂) (τ j • x) =
        M₂ ^ (p - q j) * TfcTf000.potential ⟨N, α, p, q j⟩ (v₂ j) (ℓ₂ • (τ j • x)) :=
      CriticalScale.peak_scale_field ⟨N, α, p, q j⟩ (v₂ j) (hM₂_pos j) hα0 (τ j • x)
    have hsmul_eq : ℓ₂ • (τ j • x) = (lam * ℓ₁) • x := by
      rw [smul_smul]; congr 1
      dsimp only [τ, lam, ℓ₁, ℓ₂]
      exact mul_div_cancel₀ _ hℓ₂.ne'
    rw [hsmul_eq] at hpot_v₂'
    have hpot_eq_int : TfcTf000.potential ⟨N, α, p, q j⟩ (fun y => v₂ j (ℓ₂ • y) / M₂) (τ j • x) =
        ∫ y : EucP N, (if τ j • x - y = 0 then (0 : ℝ) else
          Real.Gamma (m / 2) / (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
            ‖τ j • x - y‖ ^ (-m)) * (v₂' j (ℓ₂ • y) / M₂) ^ p := by
      have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (EucP N)) hℓ₂.ne'
      unfold TfcTf000.potential TfcTf000.lebesgue TfcTf000.absPow
      refine integral_congr_ae ?_
      filter_upwards [hqmp.ae (huniq₂ j).2.2] with y hy
      rw [hker_eq (τ j • x - y), hy]
      have hnn : 0 ≤ v₂' j (ℓ₂ • y) := by
        rcases lt_or_ge ‖ℓ₂ • y‖ (R₂' j) with hlt | hge
        · exact ((hv₂' j).2.2.2.2.1 _ hlt).le
        · rw [(hv₂' j).2.2.2.2.2 _ hge]
      rw [abs_of_nonneg (div_nonneg hnn (hM₂_pos j).le)]
    dsimp only
    rw [hpot_v₂, ← hpot_eq_int, hpot_v₂']
    have hℓ₁_pow : ℓ₁ ^ (-α) = M₁ ^ (2 * p - q j) := by
      dsimp only [ℓ₁]; rw [← Real.rpow_mul (hM₁_pos j).le]; congr 1; field_simp [hα0.ne']; ring
    rw [Real.mul_rpow hlam.le hℓ₁.le, hℓ₁_pow, Real.div_rpow (hM₂_pos j).le (hM₁_pos j).le]
    have h1 : M₁ ^ (-p) * M₁ ^ (2 * p - q j) = M₁ ^ (p - q j) := by
      rw [← Real.rpow_add (hM₁_pos j)]; congr 1; ring
    have h2 : M₂ ^ (q j - p) * M₂ ^ (p - q j) = 1 := by
      rw [← Real.rpow_add (hM₂_pos j), show q j - p + (p - q j) = 0 by ring, Real.rpow_zero]
    have h3 : (M₁ ^ (q j - p))⁻¹ = M₁ ^ (p - q j) := by
      rw [← Real.rpow_neg (hM₁_pos j).le]; congr 1; ring
    calc M₁ ^ (-p) * (lam ^ (-α) * M₁ ^ (2 * p - q j)) *
          TfcTf000.potential ⟨N, α, p, q j⟩ (v₂ j) ((lam * ℓ₁) • x)
        = lam ^ (-α) * (M₁ ^ (-p) * M₁ ^ (2 * p - q j)) *
          TfcTf000.potential ⟨N, α, p, q j⟩ (v₂ j) ((lam * ℓ₁) • x) := by ring
      _ = lam ^ (-α) * (M₁ ^ (q j - p))⁻¹ *
          TfcTf000.potential ⟨N, α, p, q j⟩ (v₂ j) ((lam * ℓ₁) • x) := by rw [h1, h3]
      _ = lam ^ (-α) * (M₂ ^ (q j - p) / M₁ ^ (q j - p)) *
          (M₂ ^ (p - q j) * TfcTf000.potential ⟨N, α, p, q j⟩ (v₂ j) ((lam * ℓ₁) • x)) := by
          rw [div_eq_mul_inv]; calc
            lam ^ (-α) * (M₁ ^ (q j - p))⁻¹ *
              TfcTf000.potential ⟨N, α, p, q j⟩ (v₂ j) ((lam * ℓ₁) • x)
              = lam ^ (-α) * (M₁ ^ (q j - p))⁻¹ * (M₂ ^ (q j - p) * M₂ ^ (p - q j)) *
                TfcTf000.potential ⟨N, α, p, q j⟩ (v₂ j) ((lam * ℓ₁) • x) := by rw [h2, mul_one]
            _ = _ := by ring
  -- Deduce weighted uniform convergence of potential w₂ to v₀
  have hV₂_lim : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ x : EucP N,
      let M₁ := essSup (u₁ j) volume
      let ℓ₁ := M₁ ^ ((q j - 2 * p) / α)
      let lam := R₂ j / R₁ j
      let w₂ := fun y => v₂ j ((lam * ℓ₁) • y) / M₁
      (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) *
        |TfcTf000.potential ⟨N, α, p, q j⟩ w₂ x - (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)| < e := by
    intro e he
    let coeff : ℕ → ℝ := fun j => (R₂ j / R₁ j) ^ (-α) * (essSup (u₂ j) volume / essSup (u₁ j) volume) ^ (q j - p)
    have hcoeff_lim : Tendsto coeff atTop (𝓝 1) := by
      have h1 : Tendsto (fun j => (R₂ j / R₁ j) ^ (-α)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.one_rpow] using
          (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp hlam_lim
      have hM_inv : Tendsto (fun j => essSup (u₂ j) volume / essSup (u₁ j) volume) atTop (𝓝 1) := by
        have := hM_ratio.inv₀ one_ne_zero
        simpa [inv_div] using this
      have h2 : Tendsto (fun j => (essSup (u₂ j) volume / essSup (u₁ j) volume) ^ (q j - p)) atTop (𝓝 1) := by
        simpa using Filter.Tendsto.rpow hM_inv (hq_lim.sub tendsto_const_nhds) (Or.inl one_ne_zero)
      simpa [coeff] using h1.mul h2
    let C₀ : ℝ := max 1 (a₀ ^ (2 : ℕ))
    have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let Cwt : ℝ := C₀ ^ (m / 2)
    have hCwt : 0 < Cwt := Real.rpow_pos_of_pos hC₀ _
    let δ₁ : ℝ := e / (8 * (4 : ℝ) ^ (m / 2))
    have hδ₁ : 0 < δ₁ := by positivity
    filter_upwards [hV₂_lim' δ₁ hδ₁,
      bubbleV_weighted_dilate_tendsto (N := N) hm_pos ha₀_pos hτ_lim (e / 4) (by positivity),
      hτ_lim.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
      hcoeff_lim.eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      (Metric.tendsto_nhds.mp hcoeff_lim) (e / (4 * Cwt)) (by positivity)] with
      j hjV₂ hjdil hτ_half hcoeff_bd hcoeff_err x
    dsimp only
    rw [hpot₂_rel j x]
    let Vtilde := ∫ y : EucP N, (if τ j • x - y = 0 then (0 : ℝ) else
        Real.Gamma (m / 2) / (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
          ‖τ j • x - y‖ ^ (-m)) * (v₂' j ((essSup (u₂ j) volume) ^ ((q j - 2 * p) / α) • y) /
            essSup (u₂ j) volume) ^ p
    let v0x := (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)
    let v0tx := (1 + ‖τ j • x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)
    have hbr_ratio : 1 + ‖x‖ ^ (2 : ℕ) ≤ 4 * (1 + ‖τ j • x‖ ^ (2 : ℕ)) := by
      have hτ_ge : (1 : ℝ) / 2 ≤ τ j := (Set.mem_Ioi.mp hτ_half).le
      have hτ2 : (1 : ℝ) / 4 ≤ (τ j) ^ (2 : ℕ) := by nlinarith
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
      nlinarith [sq_nonneg ‖x‖]
    have hwt_comp : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) ≤ (4 : ℝ) ^ (m / 2) * (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (m / 2) := by
      calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2)
          ≤ (4 * (1 + ‖τ j • x‖ ^ (2 : ℕ))) ^ (m / 2) :=
            Real.rpow_le_rpow (by positivity) hbr_ratio (by positivity)
        _ = (4 : ℝ) ^ (m / 2) * (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (m / 2) :=
            Real.mul_rpow (by norm_num) (by positivity)
    have hc2 : |coeff j| ≤ 2 := by rw [abs_of_pos hcoeff_bd.1]; exact hcoeff_bd.2.le
    have hterm1 : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|coeff j| * |Vtilde - v0tx|) < e / 4 := by
      have hV_est : (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (m / 2) * |Vtilde - v0tx| < δ₁ := by
        simpa [Vtilde, v0tx, a₀, CriticalScale.bubbleScale, m] using hjV₂ (τ j • x)
      calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|coeff j| * |Vtilde - v0tx|)
          ≤ ((4 : ℝ) ^ (m / 2) * (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (m / 2)) * (2 * |Vtilde - v0tx|) := by gcongr
        _ = 2 * (4 : ℝ) ^ (m / 2) * ((1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (m / 2) * |Vtilde - v0tx|) := by ring
        _ < 2 * (4 : ℝ) ^ (m / 2) * δ₁ := by gcongr
        _ = e / 4 := by dsimp only [δ₁]; field_simp; ring
    have hterm2 : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|coeff j - 1| * v0x) < e / 4 := by
      have hbr_le : 1 + ‖x‖ ^ (2 : ℕ) ≤ C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
        have h1 : 1 ≤ C₀ := le_max_left _ _
        have h2 : a₀ ^ (2 : ℕ) ≤ C₀ := le_max_right _ _
        rw [mul_add, mul_one]
        have h3 : ‖x‖ ^ (2 : ℕ) ≤ C₀ * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
          rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos ha₀_pos), mul_comm C₀]
          exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        linarith
      have hwt_v₀ : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * v0x ≤ Cwt := by
        calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * v0x
            ≤ (C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (m / 2) * v0x := by gcongr
          _ = Cwt * ((1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) *
                (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)) := by
              dsimp only [Cwt, v0x]; rw [Real.mul_rpow hC₀.le (by positivity)]; ring
          _ = Cwt := by
              rw [← Real.rpow_add (by positivity), show m / 2 + -m / 2 = 0 by ring, Real.rpow_zero, mul_one]
      have herr : |coeff j - 1| < e / (4 * Cwt) := by simpa [Real.dist_eq] using hcoeff_err
      calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|coeff j - 1| * v0x)
          = |coeff j - 1| * ((1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * v0x) := by ring
        _ ≤ |coeff j - 1| * Cwt := mul_le_mul_of_nonneg_left hwt_v₀ (abs_nonneg _)
        _ < (e / (4 * Cwt)) * Cwt := mul_lt_mul_of_pos_right herr hCwt
        _ = e / 4 := by field_simp [hCwt.ne']
    have hterm3 : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|coeff j| * |v0tx - v0x|) < e / 2 := by
      calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|coeff j| * |v0tx - v0x|)
          ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (2 * |v0tx - v0x|) := by gcongr
        _ = 2 * ((1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |v0tx - v0x|) := by ring
        _ < 2 * (e / 4) := by gcongr; exact hjdil x
        _ = e / 2 := by ring
    have htri : |coeff j * Vtilde - v0x| ≤
        |coeff j| * |Vtilde - v0tx| + |coeff j - 1| * v0x + |coeff j| * |v0tx - v0x| := by
      have hsp : coeff j * Vtilde - v0x =
          coeff j * (Vtilde - v0tx) + (coeff j - 1) * v0x + coeff j * (v0tx - v0x) := by ring
      rw [hsp]
      calc |coeff j * (Vtilde - v0tx) + (coeff j - 1) * v0x + coeff j * (v0tx - v0x)|
          ≤ |coeff j * (Vtilde - v0tx) + (coeff j - 1) * v0x| + |coeff j * (v0tx - v0x)| := abs_add_le _ _
        _ ≤ |coeff j * (Vtilde - v0tx)| + |(coeff j - 1) * v0x| + |coeff j * (v0tx - v0x)| := by
            linarith [abs_add_le (coeff j * (Vtilde - v0tx)) ((coeff j - 1) * v0x)]
        _ = |coeff j| * |Vtilde - v0tx| + |coeff j - 1| * v0x + |coeff j| * |v0tx - v0x| := by
            have hv0_pos : 0 < v0x := by dsimp only [v0x]; positivity
            rw [abs_mul (coeff j), abs_mul (coeff j - 1), abs_mul (coeff j), abs_of_pos hv0_pos]
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2))
    change (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |coeff j * Vtilde - v0x| < e
    linarith
  -- Uniform power decay envelope for w₁^p, w₂^p, Φ₁, Φ₂
  have hdecay : ∃ β C : ℝ, (N : ℝ) < β ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ x : EucP N,
      let M₁ := essSup (u₁ j) volume
      let ℓ₁ := M₁ ^ ((q j - 2 * p) / α)
      let lam := R₂ j / R₁ j
      let w₁ := fun y => v₁ j (ℓ₁ • y) / M₁
      let w₂ := fun y => v₂ j ((lam * ℓ₁) • y) / M₁
      let Φ₁ := fun y => TfcTf000.potential ⟨N, α, p, q j⟩ w₁ y
      let Φ₂ := fun y => lam ^ α * TfcTf000.potential ⟨N, α, p, q j⟩ w₂ y
      (w₁ x) ^ p ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) ∧
      (w₂ x) ^ p ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) ∧
      Φ₁ x ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ∧
      Φ₂ x ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
    obtain ⟨β₁, C₁, hβ₁, hC₁, hdom₁⟩ := hdec₁
    obtain ⟨β₂, C₂, hβ₂, hC₂, hdom₂⟩ := hdec₂
    let β := min β₁ β₂
    have hβ : (N : ℝ) < β := lt_min hβ₁ hβ₂
    have hβ_pos : 0 < β := hNpos.trans hβ
    let C := max (C₁ * (4 : ℝ) ^ (β₁ / 2))
      (max ((2 : ℝ) ^ p * C₂ * (16 : ℝ) ^ (β₂ / 2))
        (max C₁ ((2 : ℝ) ^ (2 : ℕ) * C₂ * (4 : ℝ) ^ (m / 2))))
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨β, C, hβ, hC_pos, ?_⟩
    have hM_inv : Tendsto (fun j => essSup (u₂ j) volume / essSup (u₁ j) volume) atTop (𝓝 1) := by
      simpa [inv_div] using hM_ratio.inv₀ one_ne_zero
    have hMqp : Tendsto (fun j => (essSup (u₂ j) volume / essSup (u₁ j) volume) ^ (q j - p)) atTop (𝓝 1) := by
      simpa using Filter.Tendsto.rpow hM_inv (hq_lim.sub tendsto_const_nhds) (Or.inl one_ne_zero)
    filter_upwards [hdom₁, hdom₂,
      hτ_lim.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
      hM_inv.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hMqp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with
      j hj₁ hj₂ hτ_half hM_lt2 hMqp_lt2 x
    let M₁ := essSup (u₁ j) volume
    let M₂ := essSup (u₂ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p) / α)
    let ℓ₂ := M₂ ^ ((q j - 2 * p) / α)
    let lam := R₂ j / R₁ j
    have hℓ₁ : 0 < ℓ₁ := Real.rpow_pos_of_pos (hM₁_pos j) _
    have hℓ₂ : 0 < ℓ₂ := Real.rpow_pos_of_pos (hM₂_pos j) _
    have hlam : 0 < lam := div_pos (hW₂ j).2.2.2.1 (hW₁ j).2.2.2.1
    have hτ_ge : (1 : ℝ) / 2 ≤ τ j := (Set.mem_Ioi.mp hτ_half).le
    have h1_nn : 0 ≤ v₁ j (ℓ₁ • x) / M₁ := by
      refine div_nonneg ?_ (hM₁_pos j).le
      rcases lt_or_ge ‖ℓ₁ • x‖ (R₁ j) with hlt | hge
      · exact ((hW₁ j).2.2.2.2.1 _ hlt).le
      · rw [(hW₁ j).2.2.2.2.2.1 _ hge]
    have h2_nn : 0 ≤ v₂ j ((lam * ℓ₁) • x) / M₁ := by
      refine div_nonneg ?_ (hM₁_pos j).le
      rcases lt_or_ge ‖(lam * ℓ₁) • x‖ (R₂ j) with hlt | hge
      · exact ((hW₂ j).2.2.2.2.1 _ hlt).le
      · rw [(hW₂ j).2.2.2.2.2.1 _ hge]
    -- Bound 1: w₁^p
    have hle1 : v₁ j (ℓ₁ • x) ≤ v₁' j (ℓ₁ • (((1 : ℝ) / 2) • x)) := by
      have h0 : v₁ j 0 = v₁' j 0 := (hW₁ j).2.2.1.trans (hv₁' j).2.2.1.symm
      have h := hrad_le_half (hW₁ j).2.1 (hv₁' j).2.1 h0 (huniq₁ j).2.2 (ℓ₁ • x)
      rwa [smul_comm ((1 : ℝ) / 2) ℓ₁ x] at h
    have hbr_half : 1 + ‖x‖ ^ (2 : ℕ) ≤ 4 * (1 + ‖((1 : ℝ) / 2) • x‖ ^ (2 : ℕ)) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; nlinarith [sq_nonneg ‖x‖]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- w₁^p
      have hbr_quarter : ((1 : ℝ) / 4) * (1 + ‖x‖ ^ (2 : ℕ)) ≤ 1 + ‖((1 : ℝ) / 2) • x‖ ^ (2 : ℕ) := by
        linarith
      have hstep : (1 + ‖((1 : ℝ) / 2) • x‖ ^ (2 : ℕ)) ^ (-β₁ / 2) ≤
          (4 : ℝ) ^ (β₁ / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) := by
        have hs := Real.rpow_le_rpow_of_nonpos (by positivity) hbr_quarter (by linarith : -β₁ / 2 ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hs
        have h4 : ((1 : ℝ) / 4) ^ (-β₁ / 2) = (4 : ℝ) ^ (β₁ / 2) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
        rw [h4] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (by linarith [min_le_left β₁ β₂]))
          (by positivity))
      calc (v₁ j (ℓ₁ • x) / M₁) ^ p
          ≤ (v₁' j (ℓ₁ • (((1 : ℝ) / 2) • x)) / M₁) ^ p :=
            Real.rpow_le_rpow h1_nn (div_le_div_of_nonneg_right hle1 (hM₁_pos j).le) (by linarith)
        _ ≤ C₁ * (1 + ‖((1 : ℝ) / 2) • x‖ ^ (2 : ℕ)) ^ (-β₁ / 2) := (hj₁ (((1 : ℝ) / 2) • x)).1
        _ ≤ C₁ * ((4 : ℝ) ^ (β₁ / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2)) :=
            mul_le_mul_of_nonneg_left hstep hC₁.le
        _ = (C₁ * (4 : ℝ) ^ (β₁ / 2)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) := by ring
        _ ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · -- w₂^p
      have hle2 : v₂ j ((lam * ℓ₁) • x) ≤ v₂' j (ℓ₂ • (((1 : ℝ) / 2) • (τ j • x))) := by
        have h0 : v₂ j 0 = v₂' j 0 := (hW₂ j).2.2.1.trans (hv₂' j).2.2.1.symm
        have hsmul : (lam * ℓ₁) • x = ℓ₂ • (τ j • x) := by
          rw [smul_smul]; congr 1; dsimp only [τ, lam, ℓ₁, ℓ₂]; exact (mul_div_cancel₀ _ hℓ₂.ne').symm
        rw [hsmul]
        have h := hrad_le_half (hW₂ j).2.1 (hv₂' j).2.1 h0 (huniq₂ j).2.2 (ℓ₂ • (τ j • x))
        rwa [smul_comm ((1 : ℝ) / 2) ℓ₂ (τ j • x)] at h
      have hbr_16 : ((1 : ℝ) / 16) * (1 + ‖x‖ ^ (2 : ℕ)) ≤ 1 + ‖((1 : ℝ) / 2) • (τ j • x)‖ ^ (2 : ℕ) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by linarith),
          mul_pow, mul_pow]
        have hτ2 : (1 : ℝ) / 4 ≤ (τ j) ^ (2 : ℕ) := by nlinarith
        nlinarith [sq_nonneg ‖x‖]
      have hstep : (1 + ‖((1 : ℝ) / 2) • (τ j • x)‖ ^ (2 : ℕ)) ^ (-β₂ / 2) ≤
          (16 : ℝ) ^ (β₂ / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) := by
        have hs := Real.rpow_le_rpow_of_nonpos (by positivity) hbr_16 (by linarith : -β₂ / 2 ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hs
        have h16 : ((1 : ℝ) / 16) ^ (-β₂ / 2) = (16 : ℝ) ^ (β₂ / 2) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
        rw [h16] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (by linarith [min_le_right β₁ β₂]))
          (by positivity))
      have hnn_rhs : 0 ≤ v₂' j (ℓ₂ • (((1 : ℝ) / 2) • (τ j • x))) / M₂ := by
        refine div_nonneg ?_ (hM₂_pos j).le
        rcases lt_or_ge ‖ℓ₂ • (((1 : ℝ) / 2) • (τ j • x))‖ (R₂' j) with hlt | hge
        · exact ((hv₂' j).2.2.2.2.1 _ hlt).le
        · rw [(hv₂' j).2.2.2.2.2 _ hge]
      have hM_le2 : M₂ / M₁ ≤ 2 := (Set.mem_Iio.mp hM_lt2).le
      calc (v₂ j ((lam * ℓ₁) • x) / M₁) ^ p
          ≤ (v₂' j (ℓ₂ • (((1 : ℝ) / 2) • (τ j • x))) / M₁) ^ p :=
            Real.rpow_le_rpow h2_nn (div_le_div_of_nonneg_right hle2 (hM₁_pos j).le) (by linarith)
        _ = ((M₂ / M₁) * (v₂' j (ℓ₂ • (((1 : ℝ) / 2) • (τ j • x))) / M₂)) ^ p := by
            congr 1; rw [div_mul_div_comm, mul_comm M₂, mul_div_mul_right _ _ (hM₂_pos j).ne']
        _ = (M₂ / M₁) ^ p * (v₂' j (ℓ₂ • (((1 : ℝ) / 2) • (τ j • x))) / M₂) ^ p :=
            Real.mul_rpow (div_pos (hM₂_pos j) (hM₁_pos j)).le hnn_rhs
        _ ≤ (2 : ℝ) ^ p * (C₂ * (1 + ‖((1 : ℝ) / 2) • (τ j • x)‖ ^ (2 : ℕ)) ^ (-β₂ / 2)) :=
            mul_le_mul (Real.rpow_le_rpow (div_pos (hM₂_pos j) (hM₁_pos j)).le hM_le2 (by linarith))
              (hj₂ (((1 : ℝ) / 2) • (τ j • x))).1 (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ p * (C₂ * ((16 : ℝ) ^ (β₂ / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2))) := by gcongr
        _ = ((2 : ℝ) ^ p * C₂ * (16 : ℝ) ^ (β₂ / 2)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) := by ring
        _ ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    · -- Φ₁
      dsimp only
      rw [hpot₁_eq j x]
      exact (hj₁ x).2.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (by positivity))
    · -- Φ₂
      change lam ^ α * TfcTf000.potential ⟨N, α, p, q j⟩ (fun y => v₂ j ((lam * ℓ₁) • y) / M₁) x ≤ _
      rw [hpot₂_rel j x]
      have hlam_cancel : lam ^ α * (lam ^ (-α) * (M₂ / M₁) ^ (q j - p)) = (M₂ / M₁) ^ (q j - p) := by
        rw [← mul_assoc, ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [← mul_assoc, hlam_cancel]
      have hbr_quarter : ((1 : ℝ) / 4) * (1 + ‖x‖ ^ (2 : ℕ)) ≤ 1 + ‖τ j • x‖ ^ (2 : ℕ) := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
        have hτ2 : (1 : ℝ) / 4 ≤ (τ j) ^ (2 : ℕ) := by nlinarith
        nlinarith [sq_nonneg ‖x‖]
      have hstep : (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤ (4 : ℝ) ^ (m / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
        have hs := Real.rpow_le_rpow_of_nonpos (by positivity) hbr_quarter (by linarith : -m / 2 ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hs
        have h4 : ((1 : ℝ) / 4) ^ (-m / 2) = (4 : ℝ) ^ (m / 2) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
        rwa [h4] at hs
      have hMqp_le : (M₂ / M₁) ^ (q j - p) ≤ (2 : ℝ) ^ (2 : ℕ) := by
        have : (M₂ / M₁) ^ (q j - p) < 2 := Set.mem_Iio.mp hMqp_lt2
        linarith
      calc (M₂ / M₁) ^ (q j - p) *
            (∫ y : EucP N, (if τ j • x - y = 0 then (0 : ℝ) else
              Real.Gamma (m / 2) / (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                ‖τ j • x - y‖ ^ (-m)) * (v₂' j (ℓ₂ • y) / M₂) ^ p)
          ≤ (2 : ℝ) ^ (2 : ℕ) * (C₂ * (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (-m / 2)) := by
            have hint_nn : 0 ≤ ∫ y : EucP N, (if τ j • x - y = 0 then (0 : ℝ) else
                Real.Gamma (m / 2) / (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                  ‖τ j • x - y‖ ^ (-m)) * (v₂' j (ℓ₂ • y) / M₂) ^ p := by
              refine integral_nonneg fun y => mul_nonneg ?_ (Real.rpow_nonneg ?_ _)
              · split_ifs
                · exact le_rfl
                · have hg1 := Real.Gamma_pos_of_pos (by linarith : 0 < m / 2)
                  have hg2 := Real.Gamma_pos_of_pos (by linarith : 0 < α / 2)
                  positivity
              · refine div_nonneg ?_ (hM₂_pos j).le
                rcases lt_or_ge ‖ℓ₂ • y‖ (R₂' j) with hlt | hge
                · exact ((hv₂' j).2.2.2.2.1 _ hlt).le
                · rw [(hv₂' j).2.2.2.2.2 _ hge]
            exact mul_le_mul hMqp_le (hj₂ (τ j • x)).2 hint_nn (by positivity)
        _ ≤ (2 : ℝ) ^ (2 : ℕ) * (C₂ * ((4 : ℝ) ^ (m / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2))) := by gcongr
        _ = ((2 : ℝ) ^ (2 : ℕ) * C₂ * (4 : ℝ) ^ (m / 2)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by ring
        _ ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) :=
            mul_le_mul_of_nonneg_right
              ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (by positivity)
  exact ⟨⟨z₁, v₁, R₁, z₂, v₂, R₂, hW₁, hW₂, hM₁_pos, hM₂_pos, hM₁_top, hM₂_top, hM_ratio,
    hR₁_lim, hR₂_lim, hlam_lim, hrho_top, hlog₁, hmass_eq, hdecay, hV₁_lim, hV₂_lim⟩⟩

/-! ### Part 5: Pointwise Equations, Boundary Match, and Non-Zero Normalization -/

lemma aligned_equations {N : ℕ} {α p : ℝ} {q : ℕ → ℝ} {u₁ u₂ : ℕ → EucP N → ℝ}
    (_hN : 1 ≤ N) (hα0 : 0 < α) (hp : 2 < p)
    (D : AlignedData N α p q u₁ u₂) (j : ℕ) :
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p) / α)
    let lam := D.R₂ j / D.R₁ j
    let ρ := D.R₁ j / ℓ₁
    let μ := M₁ ^ (2 - q j)
    let w₁ := fun y => D.v₁ j (ℓ₁ • y) / M₁
    let w₂ := fun y => D.v₂ j ((lam * ℓ₁) • y) / M₁
    let Φ₁ := fun y => TfcTf000.potential ⟨N, α, p, q j⟩ w₁ y
    let Φ₂ := fun y => lam ^ α * TfcTf000.potential ⟨N, α, p, q j⟩ w₂ y
    (∀ x : EucP N, 0 < ‖x‖ → ‖x‖ < ρ →
      scaledJump p (q j) μ ≤ w₁ x ∧ scaledJump p (q j) μ ≤ w₂ x ∧
      scaledBoundary p (q j) μ (w₁ x) = Φ₁ x ∧ scaledBoundary p (q j) μ (w₂ x) = Φ₂ x) ∧
    (∀ x : EucP N, ρ ≤ ‖x‖ → w₁ x = 0 ∧ w₂ x = 0) ∧
    (∀ x : EucP N, ‖x‖ = ρ → Φ₁ x = Φ₂ x) := by
  intro M₁ ℓ₁ lam ρ μ w₁ w₂ Φ₁ Φ₂
  have hM₁ : 0 < M₁ := D.hM₁_pos j
  have hR₁ : 0 < D.R₁ j := (D.hW₁ j).2.2.2.1
  have hR₂ : 0 < D.R₂ j := (D.hW₂ j).2.2.2.1
  have hℓ₁ : 0 < ℓ₁ := Real.rpow_pos_of_pos hM₁ _
  have hlam : 0 < lam := div_pos hR₂ hR₁
  have hpq : p < q j := (D.hW₁ j).2.2.2.2.2.2.1.isAdmissible.q_gt_p
  have hΦ₁_eq : ∀ x : EucP N, Φ₁ x = M₁ ^ (p - q j) * TfcTf000.potential ⟨N, α, p, q j⟩ (D.v₁ j) (ℓ₁ • x) :=
    fun x => CriticalScale.peak_scale_field ⟨N, α, p, q j⟩ (D.v₁ j) hM₁ hα0 x
  have hΦ₂_eq : ∀ x : EucP N, Φ₂ x = M₁ ^ (p - q j) * TfcTf000.potential ⟨N, α, p, q j⟩ (D.v₂ j) ((lam * ℓ₁) • x) := by
    intro x
    dsimp only [Φ₂, w₂]
    rw [CriticalScale.scaled_potential ⟨N, α, p, q j⟩ (D.v₂ j) hM₁ (mul_pos hlam hℓ₁) x,
      Real.mul_rpow hlam.le hℓ₁.le]
    have hℓ₁_pow : ℓ₁ ^ (-α) = M₁ ^ (2 * p - q j) := by
      dsimp only [ℓ₁]; rw [← Real.rpow_mul hM₁.le]; congr 1; field_simp [hα0.ne']; ring
    have hlam_cancel : lam ^ α * lam ^ (-α) = 1 := by
      rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
    have hM_pow : M₁ ^ (-p) * M₁ ^ (2 * p - q j) = M₁ ^ (p - q j) := by
      rw [← Real.rpow_add hM₁]; congr 1; ring
    rw [hℓ₁_pow]
    calc lam ^ α * (M₁ ^ (-p) * (lam ^ (-α) * M₁ ^ (2 * p - q j)) *
          TfcTf000.potential ⟨N, α, p, q j⟩ (D.v₂ j) ((lam * ℓ₁) • x))
        = (lam ^ α * lam ^ (-α)) * (M₁ ^ (-p) * M₁ ^ (2 * p - q j)) *
          TfcTf000.potential ⟨N, α, p, q j⟩ (D.v₂ j) ((lam * ℓ₁) • x) := by ring
      _ = M₁ ^ (p - q j) * TfcTf000.potential ⟨N, α, p, q j⟩ (D.v₂ j) ((lam * ℓ₁) • x) := by
          rw [hlam_cancel, hM_pow, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 hxρ
    have h1_pos : 0 < ‖ℓ₁ • x‖ := by rw [norm_smul, Real.norm_of_nonneg hℓ₁.le]; exact mul_pos hℓ₁ hx0
    have h1_lt : ‖ℓ₁ • x‖ < D.R₁ j := by
      rw [norm_smul, Real.norm_of_nonneg hℓ₁.le, mul_comm]; exact (lt_div_iff₀ hℓ₁).mp hxρ
    have h2_pos : 0 < ‖(lam * ℓ₁) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hlam hℓ₁).le]; exact mul_pos (mul_pos hlam hℓ₁) hx0
    have h2_lt : ‖(lam * ℓ₁) • x‖ < D.R₂ j := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hlam hℓ₁).le]
      calc lam * ℓ₁ * ‖x‖ = lam * (‖x‖ * ℓ₁) := by ring
        _ < lam * D.R₁ j := mul_lt_mul_of_pos_left ((lt_div_iff₀ hℓ₁).mp hxρ) hlam
        _ = D.R₂ j := div_mul_cancel₀ _ hR₁.ne'
    have hfl₁ : TfcTf000.BoundaryScalar.jumpValue p (q j) ≤ D.v₁ j (ℓ₁ • x) := (D.hW₁ j).2.2.2.2.2.2.2.2.2 _ h1_lt
    have hfl₂ : TfcTf000.BoundaryScalar.jumpValue p (q j) ≤ D.v₂ j ((lam * ℓ₁) • x) := (D.hW₂ j).2.2.2.2.2.2.2.2.2 _ h2_lt
    have hw₁_ge : scaledJump p (q j) μ ≤ w₁ x := by
      rw [scaledJump_eq_div hp hpq hM₁]; exact div_le_div_of_nonneg_right hfl₁ hM₁.le
    have hw₂_ge : scaledJump p (q j) μ ≤ w₂ x := by
      rw [scaledJump_eq_div hp hpq hM₁]; exact div_le_div_of_nonneg_right hfl₂ hM₁.le
    have hw₁_pos : 0 < w₁ x := (scaledJump_pos hp hpq (Real.rpow_pos_of_pos hM₁ _)).trans_le hw₁_ge
    have hw₂_pos : 0 < w₂ x := (scaledJump_pos hp hpq (Real.rpow_pos_of_pos hM₁ _)).trans_le hw₂_ge
    have hrow₁ := T24.row hp (D.hW₁ j) (ℓ₁ • x) h1_pos h1_lt
    have hrow₂ := T24.row hp (D.hW₂ j) ((lam * ℓ₁) • x) h2_pos h2_lt
    refine ⟨hw₁_ge, hw₂_ge, ?_, ?_⟩
    · rw [scaledBoundary_eq_rescaled hM₁ hw₁_pos, hΦ₁_eq x, hrow₁]
      congr 2; dsimp only [w₁]; exact mul_div_cancel₀ _ hM₁.ne'
    · rw [scaledBoundary_eq_rescaled hM₁ hw₂_pos, hΦ₂_eq x, hrow₂]
      congr 2; dsimp only [w₂]; exact mul_div_cancel₀ _ hM₁.ne'
  · intro x hxρ
    have h1_ge : D.R₁ j ≤ ‖ℓ₁ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hℓ₁.le, mul_comm]; exact (div_le_iff₀ hℓ₁).mp hxρ
    have h2_ge : D.R₂ j ≤ ‖(lam * ℓ₁) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hlam hℓ₁).le]
      calc D.R₂ j = lam * D.R₁ j := (div_mul_cancel₀ _ hR₁.ne').symm
        _ ≤ lam * (‖x‖ * ℓ₁) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hℓ₁).mp hxρ) hlam.le
        _ = lam * ℓ₁ * ‖x‖ := by ring
    exact ⟨div_eq_zero_iff.mpr (Or.inl ((D.hW₁ j).2.2.2.2.2.1 _ h1_ge)),
      div_eq_zero_iff.mpr (Or.inl ((D.hW₂ j).2.2.2.2.2.1 _ h2_ge))⟩
  · intro x hxρ
    have h1_eq : ‖ℓ₁ • x‖ = D.R₁ j := by
      rw [norm_smul, Real.norm_of_nonneg hℓ₁.le, hxρ, mul_div_cancel₀ _ hℓ₁.ne']
    have h2_eq : ‖(lam * ℓ₁) • x‖ = D.R₂ j := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hlam hℓ₁).le, hxρ]
      dsimp only [lam, ρ]; field_simp [hR₁.ne', hℓ₁.ne']
    rw [hΦ₁_eq x, hΦ₂_eq x, (D.hW₁ j).2.2.2.2.2.2.2.2.1 _ h1_eq,
      (D.hW₂ j).2.2.2.2.2.2.2.2.1 _ h2_eq]

lemma aligned_nontrivial_diff {N : ℕ} {α p : ℝ} {q : ℕ → ℝ} {u₁ u₂ : ℕ → EucP N → ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hp : 2 < p)
    (hne : ∀ j, ¬ (∃ a : EucP N, ∀ᵐ x ∂volume, u₁ j x = u₂ j (x - a)))
    (D : AlignedData N α p q u₁ u₂) (j : ℕ) :
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p) / α)
    let lam := D.R₂ j / D.R₁ j
    let w₁ := fun y => D.v₁ j (ℓ₁ • y) / M₁
    let w₂ := fun y => D.v₂ j ((lam * ℓ₁) • y) / M₁
    let Φ₁ := fun y => TfcTf000.potential ⟨N, α, p, q j⟩ w₁ y
    let Φ₂ := fun y => lam ^ α * TfcTf000.potential ⟨N, α, p, q j⟩ w₂ y
    ¬ (lam = 1 ∧ ∀ x : EucP N, Φ₁ x = Φ₂ x) := by
  intro M₁ ℓ₁ lam w₁ w₂ Φ₁ Φ₂ ⟨hlam1, hΦ⟩
  have hM₁ : 0 < M₁ := D.hM₁_pos j
  have hℓ₁ : 0 < ℓ₁ := Real.rpow_pos_of_pos hM₁ _
  have hpq : p < q j := (D.hW₁ j).2.2.2.2.2.2.1.isAdmissible.q_gt_p
  have heqs := aligned_equations hN hα0 hp D j
  have hw_ae : w₁ =ᵐ[volume] w₂ := by
    let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    filter_upwards [(volume : Measure (EucP N)).ae_ne (0 : EucP N)] with x hx
    rcases lt_or_ge ‖x‖ (D.R₁ j / ℓ₁) with hlt | hge
    · obtain ⟨hge₁, hge₂, hb₁, hb₂⟩ := heqs.1 x (norm_pos_iff.mpr hx) hlt
      exact (scaledBoundary_strictMono hp hpq (Real.rpow_pos_of_pos hM₁ _)).injOn hge₁ hge₂
        (hb₁.trans ((hΦ x).trans hb₂.symm))
    · obtain ⟨hz₁, hz₂⟩ := heqs.2.1 x hge
      exact hz₁.trans hz₂.symm
  have hv_ae : D.v₁ j =ᵐ[volume] D.v₂ j := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (EucP N)) (inv_ne_zero hℓ₁.ne')
    filter_upwards [hqmp.ae hw_ae] with y hy
    dsimp only [w₁, w₂] at hy
    rw [hlam1, one_mul, smul_inv_smul₀ hℓ₁.ne'] at hy
    exact (div_left_inj₀ hM₁.ne').mp hy
  apply hne j
  refine ⟨D.z₁ j - D.z₂ j, ?_⟩
  have hqmp₁ : QuasiMeasurePreserving (fun x : EucP N => x - D.z₁ j) volume volume :=
    (measurePreserving_sub_right volume (D.z₁ j)).quasiMeasurePreserving
  filter_upwards [hqmp₁.ae (D.hW₁ j).1, hqmp₁.ae (D.hW₂ j).1, hqmp₁.ae hv_ae] with x h1 h2 h12
  have hadd1 : x - D.z₁ j + D.z₁ j = x := sub_add_cancel x (D.z₁ j)
  have hadd2 : x - D.z₁ j + D.z₂ j = x - (D.z₁ j - D.z₂ j) := by abel
  rw [hadd1] at h1
  rw [hadd2] at h2
  exact h1.symm.trans (h12.trans h2)

end TfcTf023
