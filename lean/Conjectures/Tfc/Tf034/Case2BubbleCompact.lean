import Conjectures.Tfc.Tf034.Case2Defs

open MeasureTheory Set Filter TF022Prior TfcTf000 SmallSetInteraction PotentialRegularity HardCap
open scoped Topology

noncomputable section

namespace Tf034Case2

/-! Section 1: Uniform ball bounds and joint scalar limits. -/

private lemma ballTrial_interaction_eq {N : ℕ} {α p1 p2 q1 q2 : ℝ}
    (hp1 : 0 < p1) (hp2 : 0 < p2) :
    interaction ⟨N, α, p1, q1⟩ (AlphaZero.ballTrial N) =
      interaction ⟨N, α, p2, q2⟩ (AlphaZero.ballTrial N) := by
  unfold interaction potential
  simp only [AlphaZero.ballTrial_absPow hp1, AlphaZero.ballTrial_absPow hp2]

private lemma trialBound_mono_p {N : ℕ} {α p1 p2 : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hp1 : 0 < p1) (hp12 : p1 ≤ p2)
    (hD : 0 < interaction ⟨N, α, p1, 2⟩ (AlphaZero.ballTrial N)) :
    trialBound N α p1 ≤ trialBound N α p2 := by
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp2 : 0 < p2 := hp1.trans_le hp12
  have hDeq : interaction ⟨N, α, p2, 2⟩ (AlphaZero.ballTrial N) =
      interaction ⟨N, α, p1, 2⟩ (AlphaZero.ballTrial N) :=
    ballTrial_interaction_eq hp2 hp1
  unfold trialBound Restoration.restoredEnergy
  rw [hDeq]
  have hr1 : 0 < Restoration.restoringRatio N α p1 1
      (interaction ⟨N, α, p1, 2⟩ (AlphaZero.ballTrial N)) :=
    Restoration.restoringRatio_pos hn0 hα0 hp1 zero_lt_one hD
  have hle : Restoration.restoringRatio N α p1 1
        (interaction ⟨N, α, p1, 2⟩ (AlphaZero.ballTrial N)) ≤
      Restoration.restoringRatio N α p2 1
        (interaction ⟨N, α, p1, 2⟩ (AlphaZero.ballTrial N)) := by
    unfold Restoration.restoringRatio
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hr1.le hle (by positivity)) (by positivity)

private lemma momentBound_mono_p {N : ℕ} {α p1 p2 : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hp1 : 0 < p1) (hp12 : p1 ≤ p2)
    (hD : 0 < interaction ⟨N, α, p1, 2⟩ (AlphaZero.ballTrial N)) :
    momentBound N α p1 ≤ momentBound N α p2 := by
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp2 : 0 < p2 := hp1.trans_le hp12
  have htb : trialBound N α p1 ≤ trialBound N α p2 :=
    trialBound_mono_p hN hα0 hp1 hp12 hD
  have htb0 : 0 ≤ trialBound N α p1 := by
    unfold trialBound Restoration.restoredEnergy
    have hr1 : 0 < Restoration.restoringRatio N α p1 1
        (interaction ⟨N, α, p1, 2⟩ (AlphaZero.ballTrial N)) :=
      Restoration.restoringRatio_pos hn0 hα0 hp1 zero_lt_one hD
    positivity
  unfold momentBound
  apply mul_le_mul _ htb htb0 (by positivity)
  apply div_le_div_of_nonneg_right _ hα0.le
  nlinarith

private lemma joint_peak_diverges {N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hgs : ∀ j, IsGroundState ⟨N, α, p j, q j⟩ (u j)) :
    Tendsto (fun j => essSup (u j) volume) atTop atTop := by
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hsum : 0 < (N : ℝ) + α := add_pos hn0 hα0
  let r0 : ℝ := 4 * (N : ℝ) / ((N : ℝ) + α)
  have hr0_gt2 : 2 < r0 := by
    dsimp [r0]
    rw [lt_div_iff₀ hsum]
    linarith
  have hr0_pos : 0 < r0 := by linarith
  have hnum_pos : 0 < (N : ℝ) - α := sub_pos.mpr haN
  have hlim_ratio : Tendsto (fun j => 2 * (N : ℝ) * p j / q j) atTop (𝓝 ((N : ℝ) + α)) := by
    have h1 : Tendsto (fun j => 2 * (N : ℝ) * p j / q j) atTop
        (𝓝 (2 * (N : ℝ) * 2 / (4 * (N : ℝ) / ((N : ℝ) + α)))) :=
      (hp_lim.const_mul (2 * (N : ℝ))).div hq_lim hr0_pos.ne'
    have heq : 2 * (N : ℝ) * 2 / (4 * (N : ℝ) / ((N : ℝ) + α)) = (N : ℝ) + α := by
      field_simp [hsum.ne', hn0.ne']
      ring
    rwa [heq] at h1
  have hden_lim : Tendsto (fun j => (N : ℝ) + α - 2 * (N : ℝ) * p j / q j) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (N : ℝ) + α)).sub hlim_ratio
  apply tendsto_atTop.2
  intro B
  let K : ℝ := max 1 B
  have hK : 1 ≤ K := le_max_left _ _
  have hz : Tendsto (fun j => K ^ (r0 + 1) * ((N : ℝ) + α - 2 * (N : ℝ) * p j / q j))
      atTop (𝓝 0) := by
    simpa using hden_lim.const_mul (K ^ (r0 + 1))
  filter_upwards [hz.eventually_lt_const hnum_pos,
      hq_lim.eventually_lt_const (by linarith : r0 < r0 + 1)] with j hj hjq
  by_contra! hsmall
  have hgb := CriticalScale.ground_peak_bound (a := ⟨N, α, p j, q j⟩) (hgs j) (hp j)
  have hqj := hq j
  have hp_lt_rj : p j < 2 * (N : ℝ) * p j / ((N : ℝ) + α) := by
    rw [lt_div_iff₀ hsum]
    nlinarith [mul_pos (by linarith [hp j] : 0 < p j) hnum_pos]
  have hqj_gt2 : 2 < q j := (hp j).trans (hp_lt_rj.trans hqj)
  have hq0 : 0 < q j := by linarith
  have hd : 0 < (N : ℝ) + α - 2 * (N : ℝ) * p j / q j := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ hq0]
    rw [div_lt_iff₀ hsum] at hqj
    linarith
  have h1 := Real.rpow_le_rpow hgb.2 (hsmall.le.trans (le_max_right 1 B)) (by linarith : 0 ≤ q j - 2)
  have h2 := Real.rpow_le_rpow_of_exponent_le hK (by linarith : q j - 2 ≤ r0 + 1)
  have h3 : (N : ℝ) * (p j - 1) - α ≤ K ^ (r0 + 1) * ((N : ℝ) + α - 2 * (N : ℝ) * p j / q j) := by
    have := (div_le_iff₀ hd).mp (hgb.1.trans (h1.trans h2))
    linarith
  have h4 : (N : ℝ) - α < (N : ℝ) * (p j - 1) - α := by
    nlinarith [hp j]
  linarith

private lemma tendsto_mul_log_zero_of_pos {x : ℕ → ℝ}
    (hx : ∀ j, 0 < x j) (hlim : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun j => x j * Real.log (x j)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hsqrt : Tendsto (fun j => 2 * Real.sqrt (x j)) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hlim).const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hsqrt
  filter_upwards [hlim.eventually_lt_const zero_lt_one] with j hj1
  have hxj : 0 < x j := hx j
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hxj.le
    (Real.log_nonpos hxj.le hj1.le))]
  let s : ℝ := Real.sqrt (x j)
  have hs : 0 < s := Real.sqrt_pos.mpr hxj
  have hlogs : Real.log s⁻¹ = -(Real.log (x j)) / 2 := by
    rw [Real.log_inv, Real.log_sqrt hxj.le, neg_div]
  have hineq : Real.log s⁻¹ ≤ s⁻¹ :=
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hs)).trans (by linarith)
  have hneglog : -Real.log (x j) ≤ 2 * s⁻¹ := by linarith
  have hmul : x j * s⁻¹ = s := by
    have hsq : s * s = x j := Real.mul_self_sqrt hxj.le
    calc
      x j * s⁻¹ = (s * s) * s⁻¹ := by rw [hsq]
      _ = s := mul_inv_cancel_right₀ hs.ne' s
  calc
    -(x j * Real.log (x j)) = x j * (-Real.log (x j)) := by ring
    _ ≤ x j * (2 * s⁻¹) := mul_le_mul_of_nonneg_left hneglog hxj.le
    _ = 2 * (x j * s⁻¹) := by ring
    _ = 2 * s := by rw [hmul]

private lemma joint_jump_limits {N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α)))) :
    let L := fun j => BoundaryScalar.jumpValue (p j) (q j)
    Tendsto (fun j => (L j) ^ (2 - p j)) atTop (𝓝 1) ∧
    Tendsto (fun j => (L j) ^ (q j - p j)) atTop (𝓝 0) ∧
    Tendsto (fun j => TF022B.edgeValue (p j) (q j)) atTop (𝓝 1) := by
  intro L
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hsum : 0 < (N : ℝ) + α := add_pos hn0 hα0
  let r0 : ℝ := 4 * (N : ℝ) / ((N : ℝ) + α)
  let b0 : ℝ := 2 * ((N : ℝ) - α) / ((N : ℝ) + α)
  have hb0 : 0 < b0 := div_pos (mul_pos two_pos (sub_pos.mpr haN)) hsum
  have hr0_sub : 4 * (N : ℝ) / ((N : ℝ) + α) - 2 = b0 := by
    dsimp [b0]
    field_simp [hsum.ne']
    ring
  have hr0_pos : 0 < r0 := by dsimp [r0]; linarith
  have hqp : ∀ j, p j < q j := fun j => by
    have hpr : p j < 2 * (N : ℝ) * p j / ((N : ℝ) + α) := by
      rw [lt_div_iff₀ hsum]
      nlinarith [mul_pos (by linarith [hp j] : 0 < p j) (sub_pos.mpr haN)]
    exact hpr.trans (hq j)
  let B := fun j => q j / (2 * (q j - p j))
  let A := fun j => q j * (p j - 2) / (2 * (q j - p j))
  have hB_pos : ∀ j, 0 < B j := fun j =>
    div_pos (by linarith [hp j, hqp j]) (mul_pos two_pos (sub_pos.mpr (hqp j)))
  have hA_eq : ∀ j, A j = (p j - 2) * B j := fun j => by
    dsimp [A, B]
    ring
  have hA_pos : ∀ j, 0 < A j := fun j => by
    rw [hA_eq j]
    exact mul_pos (sub_pos.mpr (hp j)) (hB_pos j)
  have hL_pos : ∀ j, 0 < L j := fun j =>
    Real.rpow_pos_of_pos (hA_pos j) _
  have hp_sub : Tendsto (fun j => p j - 2) atTop (𝓝 0) := by
    simpa only [sub_self] using hp_lim.sub_const 2
  have hq_sub_p : Tendsto (fun j => q j - p j) atTop (𝓝 b0) := by
    simpa only [hr0_sub] using hq_lim.sub hp_lim
  have hq_sub_2 : Tendsto (fun j => q j - 2) atTop (𝓝 b0) := by
    simpa only [hr0_sub] using hq_lim.sub_const 2
  have hB_lim : Tendsto B atTop (𝓝 (r0 / (2 * b0))) :=
    hq_lim.div (hq_sub_p.const_mul 2) (mul_pos two_pos hb0).ne'
  have hB0_pos : 0 < r0 / (2 * b0) := div_pos hr0_pos (mul_pos two_pos hb0)
  have hA_lim : Tendsto A atTop (𝓝 0) := by
    have hmul := hp_sub.mul hB_lim
    rw [zero_mul] at hmul
    exact hmul.congr fun j => (hA_eq j).symm
  have hexp_lim : Tendsto (fun j => 1 / (q j - 2)) atTop (𝓝 (1 / b0)) :=
    tendsto_const_nhds.div hq_sub_2 hb0.ne'
  have hL_lim : Tendsto L atTop (𝓝 0) := by
    have h := hA_lim.rpow hexp_lim (Or.inr (one_div_pos.mpr hb0))
    rw [Real.zero_rpow (one_div_pos.mpr hb0).ne'] at h
    exact h
  have hL_qp : Tendsto (fun j => (L j) ^ (q j - p j)) atTop (𝓝 0) := by
    have h := hL_lim.rpow hq_sub_p (Or.inr hb0)
    rw [Real.zero_rpow hb0.ne'] at h
    exact h
  have hL_2p : Tendsto (fun j => (L j) ^ (2 - p j)) atTop (𝓝 1) := by
    have hlog1 : Tendsto (fun j => (p j - 2) * Real.log (p j - 2)) atTop (𝓝 0) :=
      tendsto_mul_log_zero_of_pos (fun j => sub_pos.mpr (hp j)) hp_sub
    have hlog2 : Tendsto (fun j => (p j - 2) * Real.log (B j)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hp_sub.mul (hB_lim.log hB0_pos.ne')
    have hprod : Tendsto
        (fun j => (-(1 / (q j - 2))) * ((p j - 2) * Real.log (p j - 2) +
          (p j - 2) * Real.log (B j)))
        atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using hexp_lim.neg.mul (hlog1.add hlog2)
    have hexp := hprod.rexp
    rw [Real.exp_zero] at hexp
    refine hexp.congr fun j => ?_
    rw [Real.rpow_def_of_pos (hL_pos j)]
    congr 1
    have hlogL : Real.log (L j) = (1 / (q j - 2)) * (Real.log (p j - 2) + Real.log (B j)) := by
      change Real.log ((A j) ^ (1 / (q j - 2))) = _
      rw [Real.log_rpow (hA_pos j), hA_eq j,
        Real.log_mul (sub_pos.mpr (hp j)).ne' (hB_pos j).ne']
    rw [hlogL]
    ring
  refine ⟨hL_2p, hL_qp, ?_⟩
  have hsum_lim := hL_2p.add hL_qp
  rw [add_zero] at hsum_lim
  exact hsum_lim

private lemma joint_three_and_radius_limits {N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hu : ∀ j, frozenGround N α (p j) (q j) (u j))
    (z : ℕ → Euc N) (v : ℕ → Euc N → ℝ) (R : ℕ → ℝ)
    (hwit : ∀ j, CriticalScale.CenteredWitness ⟨N, α, p j, q j⟩ (u j) (z j) (v j) (R j)) :
    let M := fun j => essSup (u j) volume
    let ℓ := fun j => (M j) ^ ((q j - 2 * p j) / α)
    Tendsto M atTop atTop ∧
    Tendsto ℓ atTop (𝓝 0) ∧
    Tendsto (fun j => (M j) ^ (2 - q j)) atTop (𝓝 0) ∧
    Tendsto (fun j => CriticalScale.interiorError (M j) (p j) (q j)) atTop (𝓝 0) ∧
    Tendsto (fun j => R j / ℓ j) atTop atTop := by
  intro M ℓ
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hsum : 0 < (N : ℝ) + α := add_pos hn0 hα0
  have hratio : α / (N : ℝ) < 1 := (div_lt_one hn0).mpr haN
  let a := fun j => (⟨N, α, p j, q j⟩ : Parameters)
  have hgs : ∀ j, IsGroundState (a j) (u j) := fun j =>
    CriticalScale.from_frozen_one hN hα0 hαn (by linarith [hp j]) (hq j) (hu j)
  have hMt : Tendsto M atTop atTop :=
    joint_peak_diverges hN hα0 hαn hp hp_lim hq hq_lim hgs
  let r0 : ℝ := 4 * (N : ℝ) / ((N : ℝ) + α)
  have hℓ_exp : (r0 - 2 * 2) / α < 0 := by
    apply div_neg_of_neg_of_pos _ hα0
    dsimp [r0]
    have hlt : 4 * (N : ℝ) / ((N : ℝ) + α) < 4 := by
      rw [div_lt_iff₀ hsum]
      linarith
    linarith
  have hℓ : Tendsto ℓ atTop (𝓝 0) :=
    CriticalScale.shrinking_power hMt
      ((hq_lim.sub (hp_lim.const_mul 2)).div_const α) hℓ_exp
  have hr0_gt2 : 2 < r0 := by
    dsimp [r0]
    rw [lt_div_iff₀ hsum]
    linarith
  have hμ : Tendsto (fun j => (M j) ^ (2 - q j)) atTop (𝓝 0) :=
    CriticalScale.shrinking_power hMt (hq_lim.const_sub 2) (by linarith)
  have hMpq : Tendsto (fun j => (M j) ^ (p j - q j)) atTop (𝓝 0) :=
    CriticalScale.shrinking_power hMt (hp_lim.sub hq_lim) (by linarith)
  obtain ⟨hL2p, _, hedge_lim⟩ := joint_jump_limits hN hα0 hαn hp hp_lim hq hq_lim
  have herr : Tendsto (fun j => CriticalScale.interiorError (M j) (p j) (q j)) atTop (𝓝 0) := by
    simpa only [CriticalScale.interiorError, zero_mul] using hMpq.mul hL2p
  have hM_pos : ∀ j, 0 < M j := fun j => (CriticalScale.peak_ae_bound (hgs j)).2
  have hℓ_pos : ∀ j, 0 < ℓ j := fun j => Real.rpow_pos_of_pos (hM_pos j) _
  let w := fun j (x : Euc N) => v j (ℓ j • x) / M j
  let ρ := fun j => absPow (p j) (w j)
  have hRad : Tendsto (fun j => R j / ℓ j) atTop atTop := by
    have hcap : ∀ j, ∀ᵐ x ∂lebesgue N, v j x ≤ M j := fun j => by
      rw [show M j = essSup (v j) (lebesgue N) from (hwit j).2.2.2.2.2.2.2.1.symm]
      exact (CriticalScale.peak_ae_bound (hwit j).2.2.2.2.2.2.1).1
    have hdata := fun j =>
      CriticalScale.density_inputs (a := a j) (hwit j).2.2.2.2.2.2.1
        (hwit j).2.2.2.1 (hwit j).2.2.2.2.2.1 (hℓ_pos j) (hcap j) (hM_pos j)
    have hpeak : ∀ j, ∃ x, 1 / 2 ≤ densityPotential N α (ρ j) x := fun j => by
      have H := CriticalScale.peak_field_floor (a := a j) (hwit j).2.2.2.2.2.2.1
      dsimp only at H
      rw [(hwit j).2.2.2.2.2.2.2.1] at H
      exact H
    let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    choose y hy using fun j => exists_norm_eq (Space N) (hwit j).2.2.2.1.le
    let x := fun j => (ℓ j)⁻¹ • y j
    have hx : ∀ j, ‖x j‖ = R j / ℓ j := fun j => by
      simp only [x, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hℓ_pos j)).le,
        hy, div_eq_mul_inv, mul_comm]
    apply CriticalScale.radius_diverges_of_edge hN hα0 haN (ρ := ρ)
      (fun j => (hdata j).1) (fun j => (hdata j).2.1) hpeak
      (fun j => ae_of_all _ (hdata j).2.2) hx
    have hedge0 : Tendsto (fun j => (M j) ^ (p j - q j) * TF022B.edgeValue (p j) (q j))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using hMpq.mul hedge_lim
    refine hedge0.congr fun j => ?_
    change _ = potential (a j) (w j) (x j)
    rw [CriticalScale.peak_scale_field (a j) (v j) (hM_pos j) hα0 (x j)]
    have hxy : ℓ j • x j = y j := by
      dsimp only [x]
      rw [smul_smul, mul_inv_cancel₀ (hℓ_pos j).ne', one_smul]
    rw [hxy, (hwit j).2.2.2.2.2.2.2.2.1 (y j) (hy j)]
    rfl
  exact ⟨hMt, hℓ, hμ, herr, hRad⟩

/-! Section 2: Joint field compactness, profile recovery, and limit PDE. -/

private lemma joint_field_ascoli {N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hu : ∀ j, frozenGround N α (p j) (q j) (u j))
    (z : ℕ → Euc N) (v : ℕ → Euc N → ℝ) (R : ℕ → ℝ)
    (hwit : ∀ j, CriticalScale.CenteredWitness ⟨N, α, p j, q j⟩ (u j) (z j) (v j) (R j)) :
    let M := fun j => essSup (u j) volume
    let ℓ := fun j => (M j) ^ ((q j - 2 * p j) / α)
    let w := fun j (x : Euc N) => v j (ℓ j • x) / M j
    let V := fun j => densityPotential N α (absPow (p j) (w j))
    let b0 := 2 * ((N : ℝ) - α) / ((N : ℝ) + α)
    ∃ (W : C(Space N, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, 1 ≤ M (φ n) ∧ p (φ n) ≤ 3) ∧
      W 0 = 1 ∧
      TendstoLocallyUniformly (fun n => V (φ n)) W atTop ∧
      TendstoLocallyUniformly (fun n => w (φ n)) (fun x => (W x) ^ (b0⁻¹)) atTop := by
  intro M ℓ w V b0
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hsum : 0 < (N : ℝ) + α := add_pos hn0 hα0
  have hm : 0 < (N : ℝ) - α := sub_pos.mpr haN
  let a := fun j => (⟨N, α, p j, q j⟩ : Parameters)
  have hgs : ∀ j, IsGroundState (a j) (u j) := fun j =>
    CriticalScale.from_frozen_one hN hα0 hαn (by linarith [(div_lt_one hn0).mpr haN, hp j])
      (hq j) (hu j)
  obtain ⟨hMt, _, hμ, herr, hRad⟩ :=
    joint_three_and_radius_limits hN hα0 hαn hp hp_lim hq hq_lim hu z v R hwit
  have hM_pos : ∀ j, 0 < M j := fun j => (CriticalScale.peak_ae_bound (hgs j)).2
  have hℓ_pos : ∀ j, 0 < ℓ j := fun j => Real.rpow_pos_of_pos (hM_pos j) _
  have hball_pos : ∀ j, 0 < interaction ⟨N, α, p j, 2⟩ (AlphaZero.ballTrial N) := fun j => by
    rw [ballTrial_interaction_eq (by linarith [hp j] : 0 < p j) (by linarith [hp 0] : 0 < p 0)
      (q1 := 2) (q2 := q 0)]
    exact (AlphaZero.ballTrial_admissible (a 0)).interaction_pos
      (hgs 0).isAdmissible (AlphaZero.ballTrial_nonzero hN)
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    ((hMt.eventually_ge_atTop 1).and (hp_lim.eventually_lt_const (by norm_num : (2 : ℝ) < 3)))
  let k : ℕ → ℕ := fun n => J + n
  have hk_mono : StrictMono k := fun _ _ h => Nat.add_lt_add_left h J
  have hk_M : ∀ n, 1 ≤ M (k n) := fun n => (hJ (k n) (Nat.le_add_right J n)).1
  have hk_p : ∀ n, p (k n) ≤ 3 := fun n => (hJ (k n) (Nat.le_add_right J n)).2.le
  let t : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
  let s : ℝ := 2 * (N : ℝ) / ((N : ℝ) - α)
  have ht1 : 1 < t := by dsimp [t]; rw [lt_div_iff₀ hsum]; linarith
  have hs1 : 1 < s := by dsimp [s]; rw [lt_div_iff₀ hm]; linarith
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hpair : 1 / s + 1 / t = 1 := by
    dsimp [s, t]
    field_simp [hn0.ne', hsum.ne', hm.ne']
    ring
  have hconj : s.HolderConjugate t :=
    Real.holderConjugate_iff.mpr ⟨hs1, by simpa only [one_div] using hpair⟩
  have hfar : (N : ℝ) < ((N : ℝ) - α) * s := by
    dsimp [s]
    rw [mul_comm, div_mul_cancel₀ _ hm.ne']
    linarith
  let f := fun n => absPow (p (k n)) (w (k n))
  let B : ℝ := (momentBound N α 3) ^ (1 / t)
  have hH : ∀ n, Integrable (f n) (lebesgue N) ∧ MemLp (f n) (ENNReal.ofReal t) (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, ‖f n x‖ ≤ 1) ∧
      (eLpNorm (f n) (ENNReal.ofReal t) (lebesgue N)).toReal ≤ B := fun n => by
    let j := k n
    have hM1 : 1 ≤ M j := hk_M n
    have hcap : ∀ᵐ x ∂lebesgue N, v j x ≤ M j := by
      rw [show M j = essSup (v j) (lebesgue N) from (hwit j).2.2.2.2.2.2.2.1.symm]
      exact (CriticalScale.peak_ae_bound (hwit j).2.2.2.2.2.2.1).1
    obtain ⟨hI, hb, _⟩ := CriticalScale.density_inputs (a := a j) (hwit j).2.2.2.2.2.2.1
      (hwit j).2.2.2.1 (hwit j).2.2.2.2.2.1 (hℓ_pos j) hcap (hM_pos j)
    have hI' : Integrable (f n) (lebesgue N) := hI
    have hLp : MemLp (f n) (ENNReal.ofReal t) (lebesgue N) := by
      apply (integrable_norm_rpow_iff hI'.aestronglyMeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top).1
      rw [ENNReal.toReal_ofReal ht0.le]
      apply hI'.mono' (hI'.aestronglyMeasurable.norm.aemeasurable.pow_const t).aestronglyMeasurable
      filter_upwards [hb] with x hx
      change ‖‖f n x‖ ^ t‖ ≤ f n x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg hx.1]
      simpa using Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one ht1.le
    let rj : ℝ := 2 * (N : ℝ) * p j / ((N : ℝ) + α)
    have hpt : p j * t = rj := by dsimp [t, rj]; ring
    have heq : ∀ x, (f n x) ^ t = |w j x| ^ rj := fun x => by
      change (|w j x| ^ (p j)) ^ t = |w j x| ^ rj
      rw [← Real.rpow_mul (abs_nonneg _), hpt]
    refine ⟨hI', hLp, hb.mono fun x h => by rw [Real.norm_of_nonneg h.1]; exact h.2, ?_⟩
    have hpr : p j < rj := by
      dsimp [rj]
      rw [lt_div_iff₀ hsum]
      nlinarith [mul_pos (by linarith [hp j] : 0 < p j) hm]
    have hmom := (CriticalScale.critical_moment_bound hN hα0 (r := rj) rfl ((hp j).trans hpr)
      (hq j) (hp j) (hwit j).2.2.2.2.2.2.1 hM1).trans
      (momentBound_mono_p hN hα0 (by linarith [hp j]) (hk_p n) (hball_pos j))
    have hpos : ∀ x, 0 ≤ f n x := fun x => Real.rpow_nonneg (abs_nonneg _) _
    rw [hLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr ht0)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht0.le]
    simp_rw [Real.norm_of_nonneg (hpos _), heq]
    change (ENNReal.ofReal ((localLq rj (w j)) ^ t⁻¹)).toReal ≤ B
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (localLq_nonneg rj (w j)) _)]
    simpa only [B, one_div] using
      Real.rpow_le_rpow (localLq_nonneg rj (w j)) hmom (inv_nonneg.mpr ht0.le)
  have hrows : ∀ x₀ : Space N, ∀ ε > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ → ∀ n,
      dist (V (k n) x) (V (k n) x₀) < ε := fun x₀ ε hε =>
    CriticalScale.uniform_field_rows hN hα0 haN hs1 ht1 hpair hfar f
      (fun n => (hH n).1) (fun n => (hH n).2.1) (fun n => (hH n).2.2.1)
      (fun n => (hH n).2.2.2) x₀ hε
  have hV_equi : Equicontinuous (fun n => V (k n)) := fun x₀ => by
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hrows x₀ ε hε
    exact ⟨δ, hδ, fun x hx n => (dist_comm (V (k n) x₀) (V (k n) x)).trans_lt (h x hx n)⟩
  have hV_bdd : ∀ x, ∃ C : ℝ, ∀ n, |V (k n) x| ≤ C := fun x => by
    let K : ℝ := (∫ y, (clippedKernel N α 1 y) ^ s ∂lebesgue N) ^ (1 / s)
    have hK : 0 ≤ K := Real.rpow_nonneg
      (integral_nonneg fun y => Real.rpow_nonneg (clippedKernel_nonneg hα0 haN zero_lt_one y) _) _
    refine ⟨K * B + kernelMassOne N α, fun n => ?_⟩
    have hnni : ∀ y : Space N, 0 ≤ f n y := fun y => Real.rpow_nonneg (abs_nonneg _) _
    have hVnn : 0 ≤ V (k n) x :=
      integral_nonneg fun y => mul_nonneg (rieszKernel_nonneg hα0 haN _) (hnni y)
    rw [abs_of_nonneg hVnn]
    have hlocal : ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x 2 → ‖f n y‖ ≤ 1 :=
      (hH n).2.2.1.mono fun y h _ => h
    have hd := (densityPotential_clipped_error hN hα0 haN (hH n).1 (by norm_num : (0 : ℝ) < 2)
      zero_le_one hlocal (δ := 1) zero_lt_one (by norm_num) (x := x) (by simp)).2
    simp only [Real.norm_eq_abs, Real.one_rpow, one_mul] at hd
    have hc := CriticalScale.clipped_holder hN hα0 haN zero_lt_one hs0 hfar hconj
      (hH n).2.1 (ae_of_all _ hnni) x
    have hL := (hH n).2.2.2
    rw [(hH n).2.1.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr ht0)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht0.le] at hL
    simp_rw [Real.norm_of_nonneg (hnni _)] at hL
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun y => Real.rpow_nonneg (hnni y) _) _)] at hL
    change clippedPotential N α 1 (f n) x ≤ K * (∫ y, (f n y) ^ t ∂lebesgue N) ^ (1 / t) at hc
    rw [one_div] at hc
    have hu_le := hc.trans (mul_le_mul_of_nonneg_left hL hK)
    change |V (k n) x - clippedPotential N α 1 (f n) x| ≤ kernelMassOne N α at hd
    linarith [(abs_le.mp hd).2]
  obtain ⟨W, ψ, hψ, hW⟩ := CriticalScale.field_subsequence (fun n => V (k n)) hV_equi hV_bdd
  let φ : ℕ → ℕ := k ∘ ψ
  have hφ : StrictMono φ := hk_mono.comp hψ
  have hV_cont : ∀ n, Continuous (V (k n)) := fun n => hV_equi.continuous n
  have hW0 : W 0 = 1 := by
    have hv0 : ∀ n, V (φ n) 0 = (M (φ n)) ^ (2 - q (φ n)) + 1 := fun n => by
      let j := φ n
      have h0 : v j 0 = essSup (v j) (lebesgue N) :=
        (hwit j).2.2.1.trans (hwit j).2.2.2.2.2.2.2.1.symm
      have hc0 : ContinuousAt (potential (a j) (fun y =>
          v j ((essSup (v j) (lebesgue N) ^ ((q j - 2 * p j) / α)) • y) /
          essSup (v j) (lebesgue N))) 0 := by
        rw [(hwit j).2.2.2.2.2.2.2.1]
        exact (hV_cont (ψ n)).continuousAt
      have hh := CriticalScale.center_field_value (hwit j).2.2.2.2.2.2.1 h0 (hwit j).2.1 hc0
      dsimp only at hh
      rw [(hwit j).2.2.2.2.2.2.2.1] at hh
      exact hh
    have hpt : Tendsto (fun n => V (φ n) 0) atTop (𝓝 (W 0)) :=
      hW.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (0 : Space N))
    have hlim : Tendsto (fun n => V (φ n) 0) atTop (𝓝 (0 + 1 : ℝ)) := by
      simp_rw [hv0]
      exact (hμ.comp hφ.tendsto_atTop).add_const 1
    simpa only [zero_add] using tendsto_nhds_unique hpt hlim
  have hnon : ∀ j x, 0 ≤ w j x := fun j x => by
    apply div_nonneg _ (hM_pos j).le
    by_cases h : ‖ℓ j • x‖ < R j
    · exact ((hwit j).2.2.2.2.1 _ h).le
    · rw [(hwit j).2.2.2.2.2.1 _ (le_of_not_gt h)]
  have hb0_pos : 0 < b0 := div_pos (mul_pos two_pos hm) hsum
  have hqp_lim : Tendsto (fun n => q (φ n) - p (φ n)) atTop (𝓝 b0) := by
    have hsub : 4 * (N : ℝ) / ((N : ℝ) + α) - 2 = b0 := by
      dsimp [b0]
      field_simp [hsum.ne']
      ring
    simpa only [Function.comp_def, hsub] using (hq_lim.sub hp_lim).comp hφ.tendsto_atTop
  have hqp_pos : ∀ n, 0 < q (φ n) - p (φ n) := fun n => by
    have hpr : p (φ n) < 2 * (N : ℝ) * p (φ n) / ((N : ℝ) + α) := by
      rw [lt_div_iff₀ hsum]
      nlinarith [mul_pos (by linarith [hp (φ n)] : 0 < p (φ n)) hm]
    linarith [hpr, hq (φ n)]
  have hcmp : ∀ n x, ‖x‖ < R (φ n) / ℓ (φ n) →
      (w (φ n) x) ^ (q (φ n) - p (φ n)) ≤ V (φ n) x ∧
      V (φ n) x ≤ (w (φ n) x) ^ (q (φ n) - p (φ n)) +
        CriticalScale.interiorError (M (φ n)) (p (φ n)) (q (φ n)) := fun n => by
    let j := φ n
    have h0 : v j 0 = essSup (v j) (lebesgue N) :=
      (hwit j).2.2.1.trans (hwit j).2.2.2.2.2.2.2.1.symm
    have hcont : Continuous (potential (a j) (fun y =>
        v j ((essSup (v j) (lebesgue N) ^ ((q j - 2 * p j) / α)) • y) /
        essSup (v j) (lebesgue N))) := by
      rw [(hwit j).2.2.2.2.2.2.2.1]
      exact hV_cont (ψ n)
    have h := CriticalScale.interior_error (hwit j).2.2.2.2.2.2.1 (hp j) (hwit j).2.2.2.1 h0
      (hwit j).2.1 (hwit j).2.2.2.2.1 (hwit j).2.2.2.2.2.1 (hwit j).2.2.2.2.2.2.2.2.2 hcont
    dsimp only at h
    rw [(hwit j).2.2.2.2.2.2.2.1] at h
    exact h
  have hw_loc : TendstoLocallyUniformly (fun n => w (φ n)) (fun x => (W x) ^ (b0⁻¹)) atTop :=
    CriticalScale.recover_profile W.continuous hW (fun n => hnon (φ n)) hqp_lim hb0_pos hqp_pos
      (hRad.comp hφ.tendsto_atTop) (herr.comp hφ.tendsto_atTop) hcmp
  exact ⟨W, φ, hφ, fun n => ⟨hk_M (ψ n), hk_p (ψ n)⟩, hW0, hW, hw_loc⟩

private lemma joint_limit_pde {N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hu : ∀ j, frozenGround N α (p j) (q j) (u j))
    (z : ℕ → Euc N) (v : ℕ → Euc N → ℝ) (R : ℕ → ℝ)
    (hwit : ∀ j, CriticalScale.CenteredWitness ⟨N, α, p j, q j⟩ (u j) (z j) (v j) (R j))
    (W : C(Space N, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hbounds : ∀ n, 1 ≤ essSup (u (φ n)) volume ∧ p (φ n) ≤ 3)
    (hW0 : W 0 = 1)
    (hV : TendstoLocallyUniformly
      (fun n => densityPotential N α
        (absPow (p (φ n)) (fun x => v (φ n) ((essSup (u (φ n)) volume ^
          ((q (φ n) - 2 * p (φ n)) / α)) • x) / essSup (u (φ n)) volume))) W atTop)
    (hw : TendstoLocallyUniformly
      (fun n x => v (φ n) ((essSup (u (φ n)) volume ^
        ((q (φ n) - 2 * p (φ n)) / α)) • x) / essSup (u (φ n)) volume)
      (fun x => (W x) ^ ((2 * ((N : ℝ) - α) / ((N : ℝ) + α))⁻¹)) atTop) :
    let M := fun j => essSup (u j) volume
    let ℓ := fun j => (M j) ^ ((q j - 2 * p j) / α)
    let w := fun j (x : Euc N) => v j (ℓ j • x) / M j
    let ρ := fun j => absPow (p j) (w j)
    let f := fun x : Space N => (W x) ^ (((N : ℝ) + α) / ((N : ℝ) - α))
    let t := 2 * (N : ℝ) / ((N : ℝ) + α)
    (∀ x, Tendsto (fun n => ρ (φ n) x) atTop (𝓝 (f x))) ∧
    (∀ x, W x = densityPotential N α f x) ∧
    (∀ x, 0 < W x) ∧
    (∀ x, 0 < f x ∧ f x ≤ 1) ∧
    f 0 = 1 ∧
    Continuous f ∧
    (∀ x, f (-x) = f x) ∧
    Integrable (fun x => (f x) ^ t) volume ∧
    0 < (∫ x, (f x) ^ t) ∧
    (∀ x, Integrable (fun y => rieszKernel N α (x - y) * f y) volume) := by
  intro M ℓ w ρ f t
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hsum : 0 < (N : ℝ) + α := add_pos hn0 hα0
  have hm : 0 < (N : ℝ) - α := sub_pos.mpr haN
  let b0 : ℝ := 2 * ((N : ℝ) - α) / ((N : ℝ) + α)
  have hb0_pos : 0 < b0 := div_pos (mul_pos two_pos hm) hsum
  have ht1 : 1 < t := by dsimp [t]; rw [lt_div_iff₀ hsum]; linarith
  have ht0 : 0 < t := zero_lt_one.trans ht1
  let a := fun j => (⟨N, α, p j, q j⟩ : Parameters)
  have hgs : ∀ j, IsGroundState (a j) (u j) := fun j =>
    CriticalScale.from_frozen_one hN hα0 hαn (by linarith [(div_lt_one hn0).mpr haN, hp j])
      (hq j) (hu j)
  have hM_pos : ∀ j, 0 < M j := fun j => (CriticalScale.peak_ae_bound (hgs j)).2
  have hℓ_pos : ∀ j, 0 < ℓ j := fun j => Real.rpow_pos_of_pos (hM_pos j) _
  have hball_pos : ∀ j, 0 < interaction ⟨N, α, p j, 2⟩ (AlphaZero.ballTrial N) := fun j => by
    rw [ballTrial_interaction_eq (by linarith [hp j] : 0 < p j) (by linarith [hp 0] : 0 < p 0)
      (q1 := 2) (q2 := q 0)]
    exact (AlphaZero.ballTrial_admissible (a 0)).interaction_pos
      (hgs 0).isAdmissible (AlphaZero.ballTrial_nonzero hN)
  have hv_mono : ∀ j {x y : Space N}, ‖x‖ ≤ ‖y‖ → v j y ≤ v j x := fun j x y hxy => by
    obtain ⟨g, hg, he⟩ := (hwit j).2.1
    rw [he y, he x]
    exact hg (norm_nonneg _) (norm_nonneg _) hxy
  have hv_cap : ∀ j x, v j x ≤ M j := fun j x =>
    (hv_mono j (x := 0) (by simp)).trans (hwit j).2.2.1.le
  have hv_nn : ∀ j x, 0 ≤ v j x := fun j x => by
    by_cases h : ‖x‖ < R j
    · exact ((hwit j).2.2.2.2.1 x h).le
    · rw [(hwit j).2.2.2.2.2.1 x (le_of_not_gt h)]
  have hw_bounds : ∀ j x, 0 ≤ w j x ∧ w j x ≤ 1 := fun j x =>
    ⟨div_nonneg (hv_nn j _) (hM_pos j).le, (div_le_one (hM_pos j)).2 (hv_cap j _)⟩
  have hρ_bounds : ∀ j x, 0 ≤ ρ j x ∧ ρ j x ≤ 1 := fun j x => by
    refine ⟨Real.rpow_nonneg (abs_nonneg _) _, ?_⟩
    change |w j x| ^ (p j) ≤ 1
    rw [abs_of_nonneg (hw_bounds j x).1]
    exact Real.rpow_le_one (hw_bounds j x).1 (hw_bounds j x).2 (by linarith [hp j])
  have hρ_mono : ∀ j {x y : Space N}, ‖x‖ ≤ ‖y‖ → ρ j y ≤ ρ j x := fun j x y hxy => by
    change |w j y| ^ (p j) ≤ |w j x| ^ (p j)
    rw [abs_of_nonneg (hw_bounds j y).1, abs_of_nonneg (hw_bounds j x).1]
    apply Real.rpow_le_rpow (hw_bounds j y).1 _ (by linarith [hp j])
    apply div_le_div_of_nonneg_right _ (hM_pos j).le
    apply hv_mono j
    simpa only [norm_smul] using mul_le_mul_of_nonneg_left hxy (norm_nonneg (ℓ j))
  have hV_pt : ∀ x, Tendsto (fun n => densityPotential N α (ρ (φ n)) x) atTop (𝓝 (W x)) := fun x =>
    hV.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hw_pt : ∀ x, Tendsto (fun n => w (φ n) x) atTop (𝓝 ((W x) ^ (b0⁻¹))) := fun x =>
    hw.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hW_nn : ∀ x, 0 ≤ W x := fun x =>
    ge_of_tendsto (hV_pt x) (Eventually.of_forall fun n =>
      integral_nonneg fun y => mul_nonneg (rieszKernel_nonneg hα0 haN _) (hρ_bounds (φ n) y).1)
  have hexp_f : b0⁻¹ * 2 = ((N : ℝ) + α) / ((N : ℝ) - α) := by
    dsimp [b0]
    field_simp [hsum.ne', hm.ne']
  have hρ_pt : ∀ x, Tendsto (fun n => ρ (φ n) x) atTop (𝓝 (f x)) := fun x => by
    have h := (hw_pt x).abs.rpow (hp_lim.comp hφ.tendsto_atTop) (Or.inr (by norm_num : (0 : ℝ) < 2))
    have heq : |(W x) ^ (b0⁻¹)| ^ (2 : ℝ) = f x := by
      rw [abs_of_nonneg (Real.rpow_nonneg (hW_nn x) _), ← Real.rpow_mul (hW_nn x), hexp_f]
    change Tendsto (fun n => |w (φ n) x| ^ (p (φ n))) atTop (𝓝 (f x))
    simpa only [Function.comp_apply, heq] using h
  have hρ_int : ∀ n, Integrable (ρ (φ n)) (lebesgue N) := fun n =>
    (CriticalScale.density_inputs (hwit (φ n)).2.2.2.2.2.2.1 (hwit (φ n)).2.2.2.1
      (hwit (φ n)).2.2.2.2.2.1 (hℓ_pos (φ n)) (ae_of_all _ (hv_cap (φ n))) (hM_pos (φ n))).1
  have hρt_int : ∀ n, Integrable (absPow t (ρ (φ n))) (lebesgue N) := fun n => by
    apply (hρ_int n).mono' ((hρ_int n).aestronglyMeasurable.aemeasurable.abs.pow_const t).aestronglyMeasurable
    apply ae_of_all
    intro y
    change ‖|ρ (φ n) y| ^ t‖ ≤ ρ (φ n) y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (hρ_bounds (φ n) y).1]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' (hρ_bounds (φ n) y).1 (hρ_bounds (φ n) y).2 zero_le_one ht1.le
  have hρt_bound : ∀ n, localLq t (ρ (φ n)) ≤ momentBound N α 3 := fun n => by
    let j := φ n
    let rj : ℝ := 2 * (N : ℝ) * p j / ((N : ℝ) + α)
    have hpt : p j * t = rj := by dsimp [t, rj]; ring
    have heq : absPow t (ρ j) = absPow rj (w j) := by
      funext y
      change |ρ j y| ^ t = |w j y| ^ rj
      rw [abs_of_nonneg (hρ_bounds j y).1]
      change (|w j y| ^ (p j)) ^ t = _
      rw [← Real.rpow_mul (abs_nonneg _), hpt]
    have hpr : p j < rj := by
      dsimp [rj]
      rw [lt_div_iff₀ hsum]
      nlinarith [mul_pos (by linarith [hp j] : 0 < p j) hm]
    change (∫ y, absPow t (ρ j) y ∂lebesgue N) ≤ _
    rw [heq]
    exact (CriticalScale.critical_moment_bound hN hα0 (r := rj) rfl ((hp j).trans hpr)
      (hq j) (hp j) (hwit j).2.2.2.2.2.2.1 (hbounds n).1).trans
      (momentBound_mono_p hN hα0 (by linarith [hp j]) (hbounds n).2 (hball_pos j))
  let d : ℝ := ((N : ℝ) + α) / 2
  let C : ℝ := max 0 ((momentBound N α 3 / AlphaZero.unitVolume N) ^ t⁻¹)
  have hdt : (N : ℝ) / t = d := by dsimp [t, d]; field_simp [hsum.ne', hn0.ne']
  have htail : ∀ᶠ n in atTop, ∀ y : Space N, y ≠ 0 → ρ (φ n) y ≤ C * ‖y‖ ^ (-d) :=
    Eventually.of_forall fun n y hy => by
      have H := CriticalScale.radial_moment_bound ht0 (fun x => (hρ_bounds (φ n) x).1)
        (fun h => hρ_mono (φ n) h) (hρt_int n) (hρt_bound n) hy
      rw [hdt] at H
      exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hW_eq : ∀ x, W x = densityPotential N α f x := fun x => by
    have hrow := CriticalScale.density_row_limit hN hα0 haN (d := d)
      (by dsimp [d]; linarith) (by dsimp [d]; linarith) (le_max_left 0 _)
      (fun n => (hρ_int n).aestronglyMeasurable) (fun n y => hρ_bounds (φ n) y) htail hρ_pt x
    exact tendsto_nhds_unique (hV_pt x) hrow
  have hf_row : ∀ x, Integrable (fun y => rieszKernel N α (x - y) * f y) volume := fun x =>
    CriticalScale.density_row_integrable hN hα0 haN (d := d)
      (by dsimp [d]; linarith) (by dsimp [d]; linarith) (le_max_left 0 _)
      (fun n => (hρ_int n).aestronglyMeasurable) (fun n y => hρ_bounds (φ n) y) htail hρ_pt x
  have hf_cont : Continuous f := W.continuous.rpow_const fun _ => Or.inr (div_pos hsum hm).le
  have hW_pos : ∀ x, 0 < W x := fun x => by
    apply lt_of_le_of_ne (hW_nn x)
    intro hx
    have hz : densityPotential N α f x = 0 := (hW_eq x).symm.trans hx.symm
    have hnn' : ∀ y, 0 ≤ rieszKernel N α (x - y) * f y := fun y =>
      mul_nonneg (rieszKernel_nonneg hα0 haN _) (Real.rpow_nonneg (hW_nn y) _)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn') (hf_row x)).1 hz
    let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hbad : f =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hzero, (volume : Measure (Space N)).ae_ne x] with y hy hxy
      exact (mul_eq_zero.mp hy).resolve_left
        (rieszKernel_pos_of_ne_zero hα0 haN (sub_ne_zero.mpr hxy.symm)).ne'
    have h0eq := congrFun (Measure.eq_of_ae_eq hbad hf_cont continuous_const) 0
    simp only [f, hW0, Real.one_rpow] at h0eq
    exact one_ne_zero h0eq
  have hf_bounds : ∀ x, 0 < f x ∧ f x ≤ 1 := fun x =>
    ⟨Real.rpow_pos_of_pos (hW_pos x) _,
     le_of_tendsto (hρ_pt x) (Eventually.of_forall fun n => (hρ_bounds (φ n) x).2)⟩
  have hf0 : f 0 = 1 := by simp [f, hW0]
  have hf_even : ∀ x, f (-x) = f x := fun x => by
    apply tendsto_nhds_unique (hρ_pt (-x))
    refine (hρ_pt x).congr fun n => ?_
    obtain ⟨g, _, hgf⟩ := (hwit (φ n)).2.1
    change |v (φ n) (ℓ (φ n) • x) / M (φ n)| ^ (p (φ n)) =
      |v (φ n) (ℓ (φ n) • (-x)) / M (φ n)| ^ (p (φ n))
    rw [hgf, hgf, smul_neg, norm_neg]
  have hft_meas : AEStronglyMeasurable (fun x => (f x) ^ t) volume :=
    (hf_cont.rpow_const fun _ => Or.inr ht0.le).aestronglyMeasurable
  have hft_le : eLpNorm (fun x => (f x) ^ t) 1 volume ≤ ENNReal.ofReal (momentBound N α 3) := by
    apply Lp.eLpNorm_le_of_ae_tendsto (f := fun n => absPow t (ρ (φ n))) _
      (fun n => (hρt_int n).aestronglyMeasurable) hft_meas
      (ae_of_all _ fun x => by
        have h := (hρ_pt x).abs.rpow_const (p := t) (Or.inr ht0.le)
        change Tendsto (fun n => |ρ (φ n) x| ^ t) atTop (𝓝 ((f x) ^ t))
        simpa only [abs_of_pos (hf_bounds x).1] using h)
    apply Eventually.of_forall
    intro n
    rw [eLpNorm_one_eq_lintegral_eNorm (hρt_int n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hρt_int n)]
    apply ENNReal.ofReal_le_ofReal
    have hnn : ∀ y, 0 ≤ absPow t (ρ (φ n)) y := fun y => Real.rpow_nonneg (abs_nonneg _) _
    simpa only [localLq, Real.norm_of_nonneg (hnn _)] using hρt_bound n
  have hf_int : Integrable (fun x => (f x) ^ t) volume :=
    memLp_one_iff_integrable.mp (hft_le.trans_lt ENNReal.ofReal_lt_top)
  have hJ_pos : 0 < ∫ x, (f x) ^ t := by
    let : (ae (volume : Measure (Space N))).NeBot := by infer_instance
    have hpp : ∀ x, 0 < (f x) ^ t := fun x => Real.rpow_pos_of_pos (hf_bounds x).1 t
    refine lt_of_le_of_ne (integral_nonneg fun x => (hpp x).le) ?_
    intro hh
    obtain ⟨x, hx⟩ :=
      ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => (hpp x).le) hf_int).mp hh.symm).exists
    exact (hpp x).ne' hx
  exact ⟨hρ_pt, hW_eq, hW_pos, hf_bounds, hf0, hf_cont, hf_even, hf_int, hJ_pos, hf_row⟩

/-! Section 3: Joint density trial comparison and optimality. -/

private lemma joint_restored_tendsto {N : ℕ} {α : ℝ}
    (hn0 : 0 < (N : ℝ)) (hα0 : 0 < α)
    {p C D : ℕ → ℝ} {p0 C0 D0 : ℝ}
    (hp0 : 0 < p0) (hC0 : 0 < C0) (hD0 : 0 < D0)
    (hp : Tendsto p atTop (𝓝 p0)) (hC : Tendsto C atTop (𝓝 C0)) (hD : Tendsto D atTop (𝓝 D0)) :
    Tendsto (fun n => Restoration.restoredEnergy N α (p n) (C n) (D n)) atTop
      (𝓝 (Restoration.restoredEnergy N α p0 C0 D0)) := by
  have hsum : 0 < (N : ℝ) + α := add_pos hn0 hα0
  have hratio_pos : 0 < Restoration.restoringRatio N α p0 C0 D0 :=
    Restoration.restoringRatio_pos hn0 hα0 hp0 hC0 hD0
  have hratio : Tendsto (fun n => Restoration.restoringRatio N α (p n) (C n) (D n)) atTop
      (𝓝 (Restoration.restoringRatio N α p0 C0 D0)) := by
    unfold Restoration.restoringRatio
    exact (((hp.const_mul 2).mul_const (N : ℝ)).mul hC).div
      (hD.const_mul ((N : ℝ) + α)) (mul_pos hsum hD0).ne'
  unfold Restoration.restoredEnergy
  exact (hC.const_mul (α / ((N : ℝ) + α))).mul
    (hratio.rpow_const (p := (N : ℝ) / α) (Or.inl hratio_pos.ne'))

private lemma joint_compact_density_trial {N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u : ℕ → Euc N → ℝ}
    (hp : ∀ n, 2 < p n) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ n, 2 * (N : ℝ) * p n / ((N : ℝ) + α) < q n)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hg : ∀ n, IsGroundState ⟨N, α, p n, q n⟩ (u n))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N, α, p n, q n⟩ (u n)) atTop (𝓝 e))
    (g : Profile N) (R0 : ℝ) (hgm : AEStronglyMeasurable g (lebesgue N))
    (hgb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hgsupp : ∀ x, R0 ≤ ‖x‖ → g x = 0)
    (hB : 0 < ∫ x, (g x) ^ (2 * (N : ℝ) / ((N : ℝ) + α)))
    (hD : 0 < ∫ x, densityPotential N α g x * g x) :
    e ≤ Restoration.restoredEnergy N α 2
      ((∫ x, (g x) ^ (2 * (N : ℝ) / ((N : ℝ) + α))) / (4 * (N : ℝ) / ((N : ℝ) + α)))
      (∫ x, densityPotential N α g x * g x) := by
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hsum : 0 < (N : ℝ) + α := add_pos hn0 hα0
  let r0 : ℝ := 4 * (N : ℝ) / ((N : ℝ) + α)
  let t : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
  have hr0_gt2 : 2 < r0 := by dsimp [r0]; rw [lt_div_iff₀ hsum]; linarith
  have hr0_pos : 0 < r0 := by linarith
  have ht_pos : 0 < t := div_pos (mul_pos two_pos hn0) hsum
  have hr0_eq : r0 = 2 * (N : ℝ) * 2 / ((N : ℝ) + α) := by dsimp [r0]; ring
  have hrt : r0 / 2 = t := by dsimp [r0, t]; ring
  let R1 : ℝ := max 1 R0
  let S : Set (Space N) := Metric.ball (0 : Space N) R1
  have hdom_int : Integrable (S.indicator (fun _ : Space N => (1 : ℝ))) (volume : Measure (Space N)) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hdom_L2 : MemLp (S.indicator (fun _ : Space N => (1 : ℝ))) 2 (volume : Measure (Space N)) :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet _ (Or.inr measure_ball_lt_top.ne)
  let v := fun n (x : Space N) => (g x) ^ ((p n)⁻¹)
  let A : ℝ := ∫ x, g x
  let B : ℝ := ∫ x, (g x) ^ t
  let D : ℝ := ∫ x, densityPotential N α g x * g x
  have hA_nn : 0 ≤ A := integral_nonneg fun x => (hgb x).1
  have hv_nn : ∀ n x, 0 ≤ v n x := fun n x => Real.rpow_nonneg (hgb x).1 _
  have hv_le1 : ∀ n x, v n x ≤ 1 := fun n x =>
    Real.rpow_le_one (hgb x).1 (hgb x).2 (inv_nonneg.mpr (by linarith [hp n]))
  have hv_zero : ∀ n x, x ∉ S → v n x = 0 := fun n x hx => by
    have hge : R0 ≤ ‖x‖ :=
      (le_max_right 1 R0).trans (by simpa only [S, Metric.mem_ball, dist_zero_right, not_lt] using hx)
    have hpn : (p n)⁻¹ ≠ 0 := inv_ne_zero (show p n ≠ 0 by linarith [hp n])
    simp only [v, hgsupp x hge, Real.zero_rpow hpn]
  have hv_meas : ∀ n, AEStronglyMeasurable (v n) (lebesgue N) := fun n =>
    (hgm.aemeasurable.pow_const (p n)⁻¹).aestronglyMeasurable
  have hv_L2 : ∀ n, MemLp (v n) 2 (lebesgue N) := fun n => by
    apply hdom_L2.mono' (hv_meas n) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hv_nn n x)]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hv_le1 n x
    · rw [indicator_of_notMem hx, hv_zero n x hx]
  have hv_absPow : ∀ n, absPow (p n) (v n) = g := fun n => by
    funext x
    change |v n x| ^ (p n) = g x
    rw [abs_of_nonneg (hv_nn n x)]
    exact Real.rpow_inv_rpow (hgb x).1 (by linarith [hp n])
  have hv_nz : ∀ n, NonzeroAE (v n) := fun n hzero => by
    have hgz : (fun x => (g x) ^ t) =ᵐ[lebesgue N] 0 := hzero.mono fun x hx => by
      have hgx : g x = 0 := by
        have h1 := congrFun (hv_absPow n) x
        change |v n x| ^ (p n) = g x at h1
        change v n x = 0 at hx
        rw [hx, abs_zero, Real.zero_rpow (by linarith [hp n])] at h1
        exact h1.symm
      change (g x) ^ t = 0
      rw [hgx, Real.zero_rpow ht_pos.ne']
    have hz : B = 0 := by
      change (∫ x, (g x) ^ t ∂lebesgue N) = 0
      simpa using integral_congr_ae hgz
    linarith [hB]
  have hv_mass : Tendsto (fun n => massL2 (v n)) atTop (𝓝 A) := by
    have heq : ∀ n x, |v n x| ^ (2 : ℕ) = (g x) ^ (2 / p n) := fun n x => by
      rw [abs_of_nonneg (hv_nn n x), ← Real.rpow_natCast, ← Real.rpow_mul (hgb x).1]
      congr 1; push_cast; ring
    have hlim : ∀ x, Tendsto (fun n => (g x) ^ (2 / p n)) atTop (𝓝 (g x)) := fun x => by
      have h0 : Tendsto (fun n => 2 / p n) atTop (𝓝 ((2 : ℝ) / 2)) :=
        (tendsto_const_nhds (x := (2 : ℝ))).div hp_lim (two_ne_zero : (2 : ℝ) ≠ 0)
      have h1 : Tendsto (fun n => 2 / p n) atTop (𝓝 (1 : ℝ)) := by
        rwa [div_self (two_ne_zero : (2 : ℝ) ≠ 0)] at h0
      simpa only [Real.rpow_one] using tendsto_const_nhds.rpow h1 (Or.inr zero_lt_one)
    refine (tendsto_integral_filter_of_dominated_convergence
      (S.indicator (fun _ : Space N => (1 : ℝ)))
      (Eventually.of_forall fun n => (hgm.aemeasurable.pow_const (2 / p n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun x => ?_) hdom_int
      (ae_of_all _ hlim)).congr (fun n => by
        unfold massL2; simp_rw [heq])
    have hp2 : 0 < 2 / p n := div_pos two_pos (by linarith [hp n])
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hgb x).1 _)]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact Real.rpow_le_one (hgb x).1 (hgb x).2 hp2.le
    · have hge : R0 ≤ ‖x‖ :=
        (le_max_right 1 R0).trans (by simpa only [S, Metric.mem_ball, dist_zero_right, not_lt] using hx)
      rw [indicator_of_notMem hx, hgsupp x hge, Real.zero_rpow hp2.ne']
  have hv_Lq : Tendsto (fun n => localLq (q n) (v n)) atTop (𝓝 B) := by
    have hq_pos : ∀ n, 0 < q n := fun n => by
      have hpr : p n < 2 * (N : ℝ) * p n / ((N : ℝ) + α) := by
        rw [lt_div_iff₀ hsum]
        nlinarith [mul_pos (by linarith [hp n] : 0 < p n) (sub_pos.mpr haN)]
      linarith [hp n, hpr, hq n]
    have heq : ∀ n x, absPow (q n) (v n) x = (g x) ^ (q n / p n) := fun n x => by
      change |v n x| ^ (q n) = _
      rw [abs_of_nonneg (hv_nn n x), ← Real.rpow_mul (hgb x).1]
      congr 1; ring
    have hlim : ∀ x, Tendsto (fun n => (g x) ^ (q n / p n)) atTop (𝓝 ((g x) ^ t)) := fun x => by
      have h0 : Tendsto (fun n => q n / p n) atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α) / 2)) :=
        hq_lim.div hp_lim (two_ne_zero : (2 : ℝ) ≠ 0)
      have hrt' : 4 * (N : ℝ) / ((N : ℝ) + α) / 2 = t := by dsimp [t]; ring
      have h1 : Tendsto (fun n => q n / p n) atTop (𝓝 t) := by rwa [hrt'] at h0
      exact tendsto_const_nhds.rpow h1 (Or.inr ht_pos)
    refine (tendsto_integral_filter_of_dominated_convergence
      (S.indicator (fun _ : Space N => (1 : ℝ)))
      (Eventually.of_forall fun n => (hgm.aemeasurable.pow_const (q n / p n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun x => ?_) hdom_int
      (ae_of_all _ hlim)).congr (fun n => by
        unfold localLq; simp_rw [heq])
    have hqp_pos : 0 < q n / p n := div_pos (hq_pos n) (by linarith [hp n])
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hgb x).1 _)]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact Real.rpow_le_one (hgb x).1 (hgb x).2 hqp_pos.le
    · have hge : R0 ≤ ‖x‖ :=
        (le_max_right 1 R0).trans (by simpa only [S, Metric.mem_ball, dist_zero_right, not_lt] using hx)
      rw [indicator_of_notMem hx, hgsupp x hge, Real.zero_rpow hqp_pos.ne']
  have hbound : ∀ c : ℝ, 0 < c →
      e ≤ Restoration.restoredEnergy N α 2 (c ^ (2 - r0) * A / 2 + B / r0) D := fun c hc => by
    rw [← CriticalScale.critical_amplitude_restoration hα0 hn0 hr0_eq hc two_pos hA_nn hB hD]
    have hC0 : 0 < c ^ (2 : ℝ) * A / 2 + c ^ r0 * B / r0 := by positivity
    have hD0 : 0 < c ^ (2 * (2 : ℝ)) * D := mul_pos (Real.rpow_pos_of_pos hc _) hD
    have hC_lim : Tendsto (fun n =>
        c ^ (2 : ℝ) * massL2 (v n) / 2 + c ^ (q n) * localLq (q n) (v n) / q n)
        atTop (𝓝 (c ^ (2 : ℝ) * A / 2 + c ^ r0 * B / r0)) := by
      have h1 := (hv_mass.const_mul (c ^ (2 : ℝ))).div_const 2
      have h2 := ((tendsto_const_nhds.rpow hq_lim (Or.inl hc.ne')).mul hv_Lq).div hq_lim hr0_pos.ne'
      exact h1.add h2
    have hD_lim : Tendsto (fun n => c ^ (2 * p n) * D) atTop (𝓝 (c ^ (2 * (2 : ℝ)) * D)) :=
      (tendsto_const_nhds.rpow (hp_lim.const_mul 2) (Or.inl hc.ne')).mul_const D
    apply le_of_tendsto_of_tendsto he
      (joint_restored_tendsto hn0 hα0 two_pos hC0 hD0 hp_lim hC_lim hD_lim)
    apply Eventually.of_forall
    intro n
    let a : Parameters := ⟨N, α, p n, q n⟩
    have hq2 : 2 ≤ q n := by
      have hpr : p n < 2 * (N : ℝ) * p n / ((N : ℝ) + α) := by
        rw [lt_div_iff₀ hsum]
        nlinarith [mul_pos (by linarith [hp n] : 0 < p n) (sub_pos.mpr haN)]
      linarith [hp n, hpr, hq n]
    have had : AdmissibleFunction a (v n) :=
      ⟨hv_L2 n, (capped_power (hv_L2 n) (ae_of_all _ fun x => by
        rw [abs_of_nonneg (hv_nn n x)]; exact hv_le1 n x) hq2).1⟩
    have had' := P2Mass.amplitude_admissible had c
    have hnz' := P2Mass.amplitude_nonzero (hv_nz n) hc.ne'
    have hD_eq : interaction a (v n) = D := by
      change (∫ x, densityPotential N α (absPow (p n) (v n)) x * absPow (p n) (v n) x) = D
      rw [hv_absPow n]
    have hi : interaction a (P2Mass.amplitude c (v n)) = c ^ (2 * p n) * D := by
      rw [AlphaZero.interaction_amplitude a (v n) hc, hD_eq]
    have hDn : 0 < c ^ (2 * p n) * D := mul_pos (Real.rpow_pos_of_pos hc _) hD
    have hh := ground_le_restored_energy (hg n) _ had' hnz'
      (had'.localEnergy_pos (hg n).isAdmissible hnz') (hi ▸ hDn)
    rw [hi] at hh
    simpa only [a, localEnergy, P2Mass.massL2_amplitude, P2Mass.localLq_amplitude _ _ hc.le,
      Real.rpow_two] using hh
  have hz := tendsto_rpow_neg_atTop (sub_pos.mpr hr0_gt2)
  have ht_c : Tendsto (fun c : ℝ => c ^ (2 - r0) * A / 2 + B / r0) atTop (𝓝 (B / r0)) := by
    simpa only [neg_sub, zero_mul, zero_div, zero_add] using
      (((hz.mul_const A).div_const 2).add_const (B / r0))
  exact ge_of_tendsto (CriticalScale.restored_cost_tendsto hn0 hα0 two_pos hD (div_pos hB hr0_pos) ht_c)
    ((eventually_gt_atTop (0 : ℝ)).mono fun c hc => hbound c hc)

private lemma joint_density_restored_le {N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u : ℕ → Euc N → ℝ}
    (hp : ∀ n, 2 < p n) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ n, 2 * (N : ℝ) * p n / ((N : ℝ) + α) < q n)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hg : ∀ n, IsGroundState ⟨N, α, p n, q n⟩ (u n))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N, α, p n, q n⟩ (u n)) atTop (𝓝 e))
    (f : Profile N) (hm : AEStronglyMeasurable f (lebesgue N))
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hI : Integrable (fun x => (f x) ^ (2 * (N : ℝ) / ((N : ℝ) + α))) volume)
    (hJ : 0 < ∫ x, (f x) ^ (2 * (N : ℝ) / ((N : ℝ) + α)))
    (hrow : ∀ x, Integrable (fun y => rieszKernel N α (x - y) * f y) volume)
    (hout : Integrable (fun x => densityPotential N α f x * f x) volume)
    (hE : 0 < ∫ x, densityPotential N α f x * f x) :
    e ≤ Restoration.restoredEnergy N α 2
      ((∫ x, (f x) ^ (2 * (N : ℝ) / ((N : ℝ) + α))) / (4 * (N : ℝ) / ((N : ℝ) + α)))
      (∫ x, densityPotential N α f x * f x) := by
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hsum : 0 < (N : ℝ) + α := add_pos hn0 hα0
  let t : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
  let r0 : ℝ := 4 * (N : ℝ) / ((N : ℝ) + α)
  have ht_pos : 0 < t := div_pos (mul_pos two_pos hn0) hsum
  have hr0_pos : 0 < r0 := div_pos (mul_pos (by norm_num) hn0) hsum
  let J : ℝ := ∫ x, (f x) ^ t
  let E : ℝ := ∫ x, densityPotential N α f x * f x
  have hf_abs1 : absPow 1 f = f := by
    funext x
    change |f x| ^ (1 : ℝ) = f x
    rw [abs_of_nonneg (hb x).1, Real.rpow_one]
  have hcut_nn : ∀ m x, 0 ≤ CriticalScale.ballCut m f x := fun m x =>
    Set.indicator_nonneg (fun y _ => (hb y).1) x
  have hcut_abs1 : ∀ m, absPow 1 (CriticalScale.ballCut m f) = CriticalScale.ballCut m f := fun m => by
    funext x
    change |CriticalScale.ballCut m f x| ^ (1 : ℝ) = CriticalScale.ballCut m f x
    rw [abs_of_nonneg (hcut_nn m x), Real.rpow_one]
  have hf_abst : absPow t f = fun x => (f x) ^ t := by
    funext x
    change |f x| ^ t = (f x) ^ t
    rw [abs_of_nonneg (hb x).1]
  have hcut_abst : ∀ m, absPow t (CriticalScale.ballCut m f) =
      fun x => (CriticalScale.ballCut m f x) ^ t := fun m => by
    funext x
    change |CriticalScale.ballCut m f x| ^ t = _
    rw [abs_of_nonneg (hcut_nn m x)]
  let B := fun m => ∫ x, (CriticalScale.ballCut m f x) ^ t
  let D := fun m => ∫ x, densityPotential N α (CriticalScale.ballCut m f) x *
      CriticalScale.ballCut m f x
  have hBB : Tendsto B atTop (𝓝 J) := by
    have h := CriticalScale.cutoff_cost hm ht_pos (hf_abst ▸ hI)
    change Tendsto (fun m => ∫ x, absPow t (CriticalScale.ballCut m f) x ∂volume) atTop
      (𝓝 (∫ x, absPow t f x ∂volume)) at h
    simp_rw [hcut_abst, hf_abst] at h
    exact h
  have hDD : Tendsto D atTop (𝓝 E) := by
    have h := CriticalScale.cutoff_interaction hα0 haN zero_lt_one f hm
      (fun x => by rw [hf_abs1]; exact hrow x)
      (by rw [hf_abs1]; exact hout)
    change Tendsto (fun m => ∫ x, densityPotential N α (absPow 1 (CriticalScale.ballCut m f)) x *
        absPow 1 (CriticalScale.ballCut m f) x ∂volume) atTop
      (𝓝 (∫ x, densityPotential N α (absPow 1 f) x * absPow 1 f x ∂volume)) at h
    simp_rw [hcut_abs1, hf_abs1] at h
    exact h
  have hlim := joint_restored_tendsto hn0 hα0 two_pos (div_pos hJ hr0_pos) hE
    tendsto_const_nhds (hBB.div_const r0) hDD
  apply ge_of_tendsto hlim
  filter_upwards [hBB.eventually (lt_mem_nhds hJ), hDD.eventually (lt_mem_nhds hE)] with m hmB hmD
  refine joint_compact_density_trial hN hα0 hαn hp hp_lim hq hq_lim hg he
    (CriticalScale.ballCut m f) (m : ℝ) (hm.indicator measurableSet_ball)
    (fun x => ⟨hcut_nn m x, ?_⟩) (fun x hx => ?_) hmB hmD
  · by_cases h : x ∈ Metric.ball (0 : Space N) (m : ℝ)
    · simpa [CriticalScale.ballCut, h] using (hb x).2
    · simp [CriticalScale.ballCut, h]
  · exact indicator_of_notMem (by simpa [Metric.mem_ball, dist_zero_right] using hx) _

private lemma joint_density_optimal {N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u : ℕ → Euc N → ℝ}
    (hp : ∀ n, 2 < p n) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ n, 2 * (N : ℝ) * p n / ((N : ℝ) + α) < q n)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hg : ∀ n, IsGroundState ⟨N, α, p n, q n⟩ (u n))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N, α, p n, q n⟩ (u n)) atTop (𝓝 e))
    (f : Profile N) (hm : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hI : Integrable (fun x => (f x) ^ (2 * (N : ℝ) / ((N : ℝ) + α))) volume)
    (hJ : 0 < ∫ x, (f x) ^ (2 * (N : ℝ) / ((N : ℝ) + α)))
    (hcost : (4 * (N : ℝ) / α) * e = ∫ x, (f x) ^ (2 * (N : ℝ) / ((N : ℝ) + α)))
    (hrow : ∀ x, Integrable (fun y => rieszKernel N α (x - y) * f y) volume)
    (hout : Integrable (fun x => densityPotential N α f x * f x) volume) :
    (∫ x, densityPotential N α f x * f x) ≤ ∫ x, (f x) ^ (2 * (N : ℝ) / ((N : ℝ) + α)) := by
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hE : 0 < ∫ x, densityPotential N α f x * f x
  · have hle := joint_density_restored_le hN hα0 hαn hp hp_lim hq hq_lim hg he
      f hm.aestronglyMeasurable hb hI hJ hrow hout hE
    have hcost' : (2 * (2 : ℝ) * (N : ℝ) / α) * e =
        ∫ x, (f x) ^ (2 * (N : ℝ) / ((N : ℝ) + α)) := by
      convert hcost using 2; ring
    have hr0 : 4 * (N : ℝ) / ((N : ℝ) + α) = 2 * (N : ℝ) * 2 / ((N : ℝ) + α) := by ring
    exact CriticalScale.interaction_le_of_equal_cost hn0 hα0 two_pos hJ hE hr0 hcost' hle
  · exact (le_of_not_gt hE).trans hJ.le

/-! Section 4: Bubble identification, subsequence extraction, and full-sequence assembly. -/

private lemma joint_identify_bubble {N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u : ℕ → Euc N → ℝ}
    (hp : ∀ n, 2 < p n) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ n, 2 * (N : ℝ) * p n / ((N : ℝ) + α) < q n)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hg : ∀ n, IsGroundState ⟨N, α, p n, q n⟩ (u n))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N, α, p n, q n⟩ (u n)) atTop (𝓝 e))
    (W : Profile N) (hW0 : W 0 = 1) (hW_pos : ∀ x, 0 < W x)
    (f : Profile N) (hf_def : ∀ x, f x = (W x) ^ (((N : ℝ) + α) / ((N : ℝ) - α)))
    (hf_cont : Continuous f) (hf_bounds : ∀ x, 0 < f x ∧ f x ≤ 1)
    (hf0 : f 0 = 1) (hf_even : ∀ x, f (-x) = f x)
    (hf_int : Integrable (fun x => (f x) ^ (2 * (N : ℝ) / ((N : ℝ) + α))) volume)
    (hJ_pos : 0 < ∫ x, (f x) ^ (2 * (N : ℝ) / ((N : ℝ) + α)))
    (hcost : (4 * (N : ℝ) / α) * e = ∫ x, (f x) ^ (2 * (N : ℝ) / ((N : ℝ) + α)))
    (hW_eq : ∀ x, W x = densityPotential N α f x) :
    (∀ x, W x = bubbleV N α x) ∧ (∀ x, f x = bubbleRho N α x) := by
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hsum : 0 < (N : ℝ) + α := add_pos hn0 hα0
  have hm : 0 < (N : ℝ) - α := sub_pos.mpr haN
  let s : ℝ := (N : ℝ) + α
  let t : ℝ := 2 * (N : ℝ) / s
  let θ : ℝ := ((N : ℝ) - α) / s
  let J : ℝ := ∫ x, (f x) ^ t
  have ht_pos : 0 < t := div_pos (mul_pos two_pos hn0) hsum
  have hst : s * t = 2 * (N : ℝ) := by dsimp [t, s]; field_simp [hsum.ne']
  have hθ1 : θ + 1 = t := by dsimp [θ, t, s]; field_simp [hsum.ne']; ring
  have hfθ : ∀ x, (f x) ^ θ = W x := fun x => by
    rw [hf_def x, ← Real.rpow_mul (hW_pos x).le]
    have h1 : ((N : ℝ) + α) / ((N : ℝ) - α) * θ = 1 := by
      dsimp [θ, s]
      field_simp [hsum.ne', hm.ne']
    rw [h1, Real.rpow_one]
  have hfEq : ∀ x, densityPotential N α f x = (f x) ^ θ := fun x =>
    (hW_eq x).symm.trans (hfθ x).symm
  obtain ⟨A, hA, hbal⟩ := CriticalScale.conformal_balance hN hf_int hJ_pos
    (fun x => congrArg (fun z : ℝ => z ^ t) (hf_even x))
  have hf_shape : ∀ x, f x = (1 + ‖x‖ ^ 2 / A ^ 2) ^ (-s / 2) := by
    refine CriticalScale.normalized_shape_of_inversions hf0 hA (fun c hcn => ?_)
    let S := CriticalScale.orthogonalRadius A c
    have hS : 0 < S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hA) (sq_nonneg _))
    let P := CriticalScale.spherePolar s c S f
    obtain ⟨hM, hrow, hout⟩ := CriticalScale.polar_critical_admissible hN hα0 haN hS c f
      hf_cont.measurable hf_bounds hf_int hJ_pos hfEq
    have hM' : (∫ x, (P x) ^ t) = J := hM
    have hPi : Integrable (fun x => (P x) ^ t) volume := by
      by_contra h
      exact hJ_pos.ne' (hM'.symm.trans (integral_undef h))
    have hle := joint_density_optimal hN hα0 hαn hp hp_lim hq hq_lim hg he P
      (CriticalScale.measurable_spherePolar s c S hf_cont.measurable)
      (CriticalScale.spherePolar_bounds hsum.le hS c (fun x => ⟨(hf_bounds x).1.le, (hf_bounds x).2⟩))
      hPi (hM' ▸ hJ_pos) (hM' ▸ hcost) hrow hout
    have hpair : ∀ (g : Profile N) (x : Space N),
        (∫ y, rieszKernel N α (x - y) * g x * g y) = densityPotential N α g x * g x := fun g x => by
      unfold densityPotential lebesgue
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)
    have horig : ∀ x, densityPotential N α f x * f x = (f x) ^ t := fun x => by
      rw [hfEq x, ← Real.rpow_add_one (hf_bounds x).1.ne', hθ1]
    have horder := CriticalScale.sphere_order_of_energy hN hα0 haN hS c f
      (fun x => by
        have hh : Integrable (fun y => rieszKernel N α (x - y) * f y) volume := by
          by_contra h
          exact (Real.rpow_pos_of_pos (hf_bounds x).1 θ).ne' ((hfEq x).symm.trans (integral_undef h))
        simpa only [mul_right_comm] using hh.mul_const (f x))
      (by simpa only [hpair, horig] using hf_int)
      (fun x => by simpa only [mul_right_comm] using (hrow x).mul_const (P x))
      (by simpa only [hpair] using hout)
      (by
        change (∫ x, densityPotential N α P x * P x) ≤ ∫ x, (P x) ^ t at hle
        rw [hM'] at hle
        simpa only [hpair, horig] using hle)
    exact CriticalScale.balanced_pointwise hN hA ht_pos hst c hcn f hf_cont
      (fun x => (hf_bounds x).1.le) (hbal c).1 (hbal c).2 horder
  have hW_shape : ∀ x, W x = (1 + ‖x‖ ^ 2 / A ^ 2) ^ (-((N : ℝ) - α) / 2) := fun x => by
    rw [← hfθ x, hf_shape x, ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖x‖ ^ 2 / A ^ 2)]
    congr 1
    dsimp [θ, s]
    field_simp [hsum.ne']
  have hW_eq0 : W 0 = densityPotential N α (fun x => (W x) ^ (((N : ℝ) + α) / ((N : ℝ) - α))) 0 := by
    have hfun : f = fun x => (W x) ^ (((N : ℝ) + α) / ((N : ℝ) - α)) := funext hf_def
    rw [← hfun]
    exact hW_eq 0
  have hA_eq : A = bubbleScale N α :=
    CriticalScale.bubble_scale_unique hN hα0 haN hA W hW0 hW_eq0 hW_shape
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold bubbleV
    rw [← hA_eq]
    exact hW_shape x
  · unfold bubbleRho
    rw [← hA_eq]
    exact hf_shape x

set_option maxHeartbeats 800000 in
private lemma joint_explicit_subsequence {N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hu : ∀ j, frozenGround N α (p j) (q j) (u j))
    (z : ℕ → Euc N) (v : ℕ → Euc N → ℝ) (R : ℕ → ℝ)
    (hwit : ∀ j, CriticalScale.CenteredWitness ⟨N, α, p j, q j⟩ (u j) (z j) (v j) (R j)) :
    let M := fun j => essSup (u j) volume
    let ℓ := fun j => (M j) ^ ((q j - 2 * p j) / α)
    let w := fun j (x : Euc N) => v j (ℓ j • x) / M j
    let V := fun j => potential ⟨N, α, p j, q j⟩ (w j)
    let t := 2 * (N : ℝ) / ((N : ℝ) + α)
    (∀ x : Euc N, bubbleV N α x = ∫ y : Euc N, rieszKernel N α (x - y) * bubbleRho N α y) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun n => V (φ n)) (bubbleV N α) atTop ∧
      Tendsto (fun n => eLpNorm (fun x : Euc N => (w (φ n) x) ^ (p (φ n)) - bubbleRho N α x)
        (ENNReal.ofReal t) volume) atTop (𝓝 0) ∧
      Tendsto (fun n => (q (φ n) - 2 * (N : ℝ) * p (φ n) / ((N : ℝ) + α)) *
        Real.log (M (φ n))) atTop (𝓝 0) := by
  intro M ℓ w V t
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hsum : 0 < (N : ℝ) + α := add_pos hn0 hα0
  have hm : 0 < (N : ℝ) - α := sub_pos.mpr haN
  have ht1 : 1 < t := by dsimp [t]; rw [lt_div_iff₀ hsum]; linarith
  have ht0 : 0 < t := zero_lt_one.trans ht1
  let a := fun j => (⟨N, α, p j, q j⟩ : Parameters)
  have hgs : ∀ j, IsGroundState (a j) (u j) := fun j =>
    CriticalScale.from_frozen_one hN hα0 hαn (by linarith [(div_lt_one hn0).mpr haN, hp j])
      (hq j) (hu j)
  have hM_pos : ∀ j, 0 < M j := fun j => (CriticalScale.peak_ae_bound (hgs j)).2
  have hℓ_pos : ∀ j, 0 < ℓ j := fun j => Real.rpow_pos_of_pos (hM_pos j) _
  have hMt : Tendsto M atTop atTop :=
    joint_peak_diverges hN hα0 hαn hp hp_lim hq hq_lim hgs
  have hball_pos : ∀ j, 0 < interaction ⟨N, α, p j, 2⟩ (AlphaZero.ballTrial N) := fun j => by
    rw [ballTrial_interaction_eq (by linarith [hp j] : 0 < p j) (by linarith [hp 0] : 0 < p 0)
      (q1 := 2) (q2 := q 0)]
    exact (AlphaZero.ballTrial_admissible (a 0)).interaction_pos
      (hgs 0).isAdmissible (AlphaZero.ballTrial_nonzero hN)
  obtain ⟨W, φ, hφ, hbounds, hW0, hV_loc, hw_loc⟩ :=
    joint_field_ascoli hN hα0 hαn hp hp_lim hq hq_lim hu z v R hwit
  obtain ⟨hρ_pt, hW_eq, hW_pos, hf_bounds, hf0, hf_cont, hf_even, hf_int, hJ_pos, hf_row⟩ :=
    joint_limit_pde hN hα0 hαn hp hp_lim hq hu z v R hwit W φ hφ hbounds hW0 hV_loc hw_loc
  let f : Profile N := fun x => (W x) ^ (((N : ℝ) + α) / ((N : ℝ) - α))
  let ρ := fun j => absPow (p j) (w j)
  have hq2 : ∀ j, 2 ≤ q j := fun j => by
    have hpr : p j < 2 * (N : ℝ) * p j / ((N : ℝ) + α) := by
      rw [lt_div_iff₀ hsum]
      nlinarith only [mul_pos (zero_lt_two.trans (hp j)) hm]
    exact ((hp j).trans (hpr.trans (hq j))).le
  have hE_mem : ∀ n, energy (a (φ n)) (u (φ n)) ∈ Icc 0 (trialBound N α 3) := fun n => by
    let j := φ n
    have hpj : 0 < p j := zero_lt_two.trans (hp j)
    have H := CriticalScale.ground_mass_cost (hgs j) (one_lt_two.trans (hp j)) (hq2 j)
    have hfac : 0 < 2 * p j * (N : ℝ) / α := by positivity
    have hpos : 0 ≤ massL2 (u j) + localLq (q j) (u j) := by
      exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (localLq_nonneg _ _)
    refine ⟨nonneg_of_mul_nonneg_right (H ▸ hpos) hfac,
      (trial_energy_bound (hgs j) (hq2 j)).trans
        (trialBound_mono_p hN hα0 hpj (hbounds n).2 (hball_pos j))⟩
  obtain ⟨e, _, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq hE_mem
  let σ : ℕ → ℕ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hp_σ : ∀ n, 2 < p (σ n) := fun n => hp (σ n)
  have hp_σ_lim : Tendsto (fun n => p (σ n)) atTop (𝓝 2) := hp_lim.comp hσ.tendsto_atTop
  have hq_σ : ∀ n, 2 * (N : ℝ) * p (σ n) / ((N : ℝ) + α) < q (σ n) := fun n => hq (σ n)
  have hq_σ_lim : Tendsto (fun n => q (σ n)) atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))) :=
    hq_lim.comp hσ.tendsto_atTop
  have he_v : Tendsto (fun n => energy (a (σ n)) (v (σ n))) atTop (𝓝 e) := by
    refine he.congr fun n => ?_
    let j := σ n
    have htr : v j =ᵐ[lebesgue N] TfcTf000.translate (-(z j)) (u j) := by
      change v j =ᵐ[lebesgue N] fun x => u j (x - -(z j))
      simpa only [sub_neg_eq_add] using (hwit j).1
    exact ((energy_congr_ae (params := a j) htr).trans (energy_translate _ _ _)).symm
  have hθ_eq : ∀ x, densityPotential N α f x * f x = (f x) ^ t := fun x => by
    rw [← hW_eq x]
    change W x * (W x) ^ (((N : ℝ) + α) / ((N : ℝ) - α)) =
      ((W x) ^ (((N : ℝ) + α) / ((N : ℝ) - α))) ^ t
    rw [mul_comm, ← Real.rpow_add_one (hW_pos x).ne', ← Real.rpow_mul (hW_pos x).le]
    congr 1
    dsimp [t]
    field_simp [hsum.ne', hm.ne']
    ring
  have hceil_raw := joint_density_restored_le hN hα0 hαn hp_σ hp_σ_lim hq_σ hq_σ_lim
    (fun n => (hwit (σ n)).2.2.2.2.2.2.1) he_v f hf_cont.aestronglyMeasurable
    (fun x => ⟨(hf_bounds x).1.le, (hf_bounds x).2⟩) hf_int hJ_pos hf_row
    (hf_int.congr (ae_of_all _ fun x => (hθ_eq x).symm))
    (by simpa only [hθ_eq] using hJ_pos)
  have hceil : (4 * (N : ℝ) / α) * e ≤ ∫ x, (f x) ^ t := by
    let J : ℝ := ∫ x, (f x) ^ t
    let r0 : ℝ := 4 * (N : ℝ) / ((N : ℝ) + α)
    have hJ_ne : J ≠ 0 := hJ_pos.ne'
    have hratio1 : Restoration.restoringRatio N α 2 (J / r0) J = 1 := by
      unfold Restoration.restoringRatio
      dsimp [r0]
      field_simp [hsum.ne', hn0.ne', hJ_ne]
      ring
    have hE_eq : (∫ x, densityPotential N α f x * f x) = J := by
      change (∫ x, densityPotential N α f x * f x) = ∫ x, (f x) ^ t
      simp_rw [hθ_eq]
    rw [hE_eq] at hceil_raw
    unfold Restoration.restoredEnergy at hceil_raw
    change e ≤ α / ((N : ℝ) + α) * (J / r0) *
      (Restoration.restoringRatio N α 2 (J / r0) J) ^ ((N : ℝ) / α) at hceil_raw
    rw [hratio1, Real.one_rpow, mul_one] at hceil_raw
    have hfac : (4 * (N : ℝ) / α) * (α / ((N : ℝ) + α) * (J / r0)) = J := by
      dsimp [r0]
      field_simp [hα0.ne', hsum.ne', hn0.ne']
    calc
      (4 * (N : ℝ) / α) * e ≤ (4 * (N : ℝ) / α) * (α / ((N : ℝ) + α) * (J / r0)) :=
        mul_le_mul_of_nonneg_left hceil_raw (by positivity)
      _ = J := hfac
  have hv_nn : ∀ j x, 0 ≤ v j x := fun j x => by
    by_cases h : ‖x‖ < R j
    · exact ((hwit j).2.2.2.2.1 x h).le
    · rw [(hwit j).2.2.2.2.2.1 x (le_of_not_gt h)]
  have hw_nn : ∀ j x, 0 ≤ w j x := fun j x => div_nonneg (hv_nn j _) (hM_pos j).le
  have hρ_bounds : ∀ j x, 0 ≤ ρ j x ∧ ρ j x ≤ 1 := fun j x => by
    have hv_cap : v j (ℓ j • x) ≤ M j := by
      obtain ⟨g, hg, he⟩ := (hwit j).2.1
      calc
        v j (ℓ j • x) = g ‖ℓ j • x‖ := he _
        _ ≤ g ‖(0 : Space N)‖ := hg (norm_nonneg _) (norm_nonneg _) (by simp)
        _ = v j 0 := (he 0).symm
        _ = M j := (hwit j).2.2.1
    refine ⟨Real.rpow_nonneg (abs_nonneg _) _, ?_⟩
    change |w j x| ^ (p j) ≤ 1
    rw [abs_of_nonneg (hw_nn j x)]
    exact Real.rpow_le_one (hw_nn j x) ((div_le_one (hM_pos j)).2 hv_cap) (zero_lt_two.trans (hp j)).le
  have hρ_int : ∀ n, Integrable (ρ (σ n)) (lebesgue N) := fun n => by
    let j := σ n
    have hcap : ∀ᵐ x ∂lebesgue N, v j x ≤ M j := by
      rw [show M j = essSup (v j) (lebesgue N) from (hwit j).2.2.2.2.2.2.2.1.symm]
      exact (CriticalScale.peak_ae_bound (hwit j).2.2.2.2.2.2.1).1
    exact (CriticalScale.density_inputs (hwit j).2.2.2.2.2.2.1 (hwit j).2.2.2.1
      (hwit j).2.2.2.2.2.1 (hℓ_pos j) hcap (hM_pos j)).1
  have hρt_int : ∀ n, Integrable (absPow t (ρ (σ n))) (lebesgue N) := fun n => by
    apply (hρ_int n).mono' ((hρ_int n).aestronglyMeasurable.aemeasurable.abs.pow_const t).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖|ρ (σ n) x| ^ t‖ ≤ ρ (σ n) x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (hρ_bounds (σ n) x).1]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' (hρ_bounds (σ n) x).1 (hρ_bounds (σ n) x).2 zero_le_one ht1.le
  have hft_abs : absPow t f = fun x => (f x) ^ t := by
    funext x
    change |f x| ^ t = _
    rw [abs_of_nonneg (hf_bounds x).1.le]
  have hf_local : localLq t f = ∫ x, (f x) ^ t := by
    unfold localLq lebesgue
    rw [hft_abs]
  obtain ⟨L, hL, hLt⟩ := CriticalScale.moment_floor ht0 hρt_int (hft_abs ▸ hf_int)
    (fun x => (hρ_pt x).comp hψ.tendsto_atTop)
  rw [hf_local] at hLt
  let r := fun j => 2 * (N : ℝ) * p j / ((N : ℝ) + α)
  let S := fun n => massL2 (v (σ n)) + localLq (q (σ n)) (v (σ n))
  have hS_lim : Tendsto S atTop (𝓝 ((4 * (N : ℝ) / α) * e)) := by
    have hS_eq : ∀ n, S n = (2 * p (σ n) * (N : ℝ) / α) * energy (a (σ n)) (v (σ n)) := fun n =>
      CriticalScale.ground_mass_cost (a := a (σ n)) (v := v (σ n))
        (hwit (σ n)).2.2.2.2.2.2.1 (one_lt_two.trans (hp (σ n))) (hq2 (σ n))
    have hfac : Tendsto (fun n => 2 * p (σ n) * (N : ℝ) / α) atTop (𝓝 (4 * (N : ℝ) / α)) := by
      have h1 := ((hp_σ_lim.const_mul 2).mul_const (N : ℝ)).div_const α
      convert h1 using 2
      ring
    exact (hfac.mul he_v).congr fun n => (hS_eq n).symm
  have hm_eq : ∀ n, localLq t (ρ (σ n)) =
      (M (σ n)) ^ (-((N : ℝ) / α) * (q (σ n) - r (σ n))) * localLq (r (σ n)) (v (σ n)) := fun n => by
    let j := σ n
    have hpt : p j * t = r j := by dsimp [t, r]; ring
    have heq : absPow t (ρ j) = absPow (r j) (w j) := by
      funext x
      change |ρ j x| ^ t = |w j x| ^ (r j)
      rw [abs_of_nonneg (hρ_bounds j x).1]
      change (|w j x| ^ (p j)) ^ t = _
      rw [← Real.rpow_mul (abs_nonneg _), hpt]
    change (∫ x, absPow t (ρ j) x ∂lebesgue N) = _
    rw [heq]
    exact CriticalScale.critical_moment_identity (r := r j) hα0 hn0 rfl (hM_pos j) (v j)
  have hU_le : ∀ n, 0 ≤ localLq (r (σ n)) (v (σ n)) ∧ localLq (r (σ n)) (v (σ n)) ≤ S n := fun n => by
    have hr2 : 2 < r (σ n) := by
      have hpr : p (σ n) < r (σ n) := by
        dsimp [r]
        rw [lt_div_iff₀ hsum]
        nlinarith only [mul_pos (zero_lt_two.trans (hp (σ n))) hm]
      exact (hp (σ n)).trans hpr
    exact ⟨localLq_nonneg _ _,
      CriticalScale.intermediate_moment hr2 (hq (σ n)) (hwit (σ n)).2.2.2.2.2.2.1⟩
  obtain ⟨hcost, hmom_lim, hlog_lim⟩ := CriticalScale.no_loss
    (a := (N : ℝ) / α) (B := ∫ x, (f x) ^ t) (e := (4 * (N : ℝ) / α) * e)
    (div_pos hn0 hα0) hJ_pos hceil (hMt.comp hσ.tendsto_atTop)
    (fun n => (sub_pos.mpr (hq (σ n))).le) (Eventually.of_forall hL) hLt hU_le hS_lim hm_eq
  have hρ_Lp : ∀ n, MemLp (ρ (σ n)) (ENNReal.ofReal t) (lebesgue N) := fun n => by
    apply (integrable_norm_rpow_iff (hρ_int n).aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal ht0.le]
    exact hρt_int n
  have hf_Lp : MemLp f (ENNReal.ofReal t) (lebesgue N) := by
    apply (integrable_norm_rpow_iff hf_cont.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal ht0.le]
    change Integrable (absPow t f) (lebesgue N)
    rw [hft_abs]
    exact hf_int
  have hstrong := CriticalScale.strong_of_power_moments ht1.le hρ_Lp hf_Lp
    (fun n x => (hρ_bounds (σ n) x).1) (fun x => (hf_bounds x).1.le)
    (fun x => (hρ_pt x).comp hψ.tendsto_atTop) (hf_local.symm ▸ hmom_lim)
  obtain ⟨hW_id, hf_id⟩ := joint_identify_bubble hN hα0 hαn hp_σ hp_σ_lim hq_σ hq_σ_lim
    (fun n => (hwit (σ n)).2.2.2.2.2.2.1) he_v W hW0 hW_pos f (fun _ => rfl)
    hf_cont hf_bounds hf0 hf_even hf_int hJ_pos hcost hW_eq
  have h_pde : ∀ x : Euc N,
      bubbleV N α x = ∫ y : Euc N, rieszKernel N α (x - y) * bubbleRho N α y := fun x => by
    rw [← hW_id x, hW_eq x]
    change (∫ y, rieszKernel N α (x - y) * f y) = _
    congr 1; funext y; rw [hf_id y]
  have hV_sub : TendstoLocallyUniformly (fun n => V (σ n)) (bubbleV N α) atTop := by
    have hW_eq_fn : (W : Space N → ℝ) = bubbleV N α := funext hW_id
    rw [← hW_eq_fn]
    intro U hU x
    obtain ⟨S0, hS0, h1⟩ := hV_loc U hU x
    exact ⟨S0, hS0, hψ.tendsto_atTop.eventually h1⟩
  have hρ_sub : Tendsto (fun n => eLpNorm
      (fun x : Euc N => (w (σ n) x) ^ (p (σ n)) - bubbleRho N α x)
      (ENNReal.ofReal t) volume) atTop (𝓝 0) := by
    refine hstrong.congr fun n => ?_
    congr 1
    funext x
    change |w (σ n) x| ^ (p (σ n)) - f x = _
    rw [abs_of_nonneg (hw_nn (σ n) x), hf_id x]
  exact ⟨h_pde, σ, hσ, hV_sub, hρ_sub, hlog_lim⟩

theorem build_joint_bubble
    {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hu : ∀ j, HardCap.frozenGround N α (p j) (q j) (u j)) :
    Nonempty (JointBubbleOutput N α p q u) := by
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hgs : ∀ j, IsGroundState ⟨N, α, p j, q j⟩ (u j) := fun j =>
    CriticalScale.from_frozen_one hN hα0 hαn (by linarith [(div_lt_one hn0).mpr haN, hp j])
      (hq j) (hu j)
  choose z v R hW using fun j => CriticalScale.exists_centeredWitness (hgs j) (hp j)
  have hM_pos : ∀ j, 0 < essSup (u j) volume := fun j => (CriticalScale.peak_ae_bound (hgs j)).2
  obtain ⟨hM_top, _, _, _, hS_top⟩ :=
    joint_three_and_radius_limits hN hα0 hαn hp hp_lim hq hq_lim hu z v R hW
  obtain ⟨_, _, h_edge_lim⟩ := joint_jump_limits hN hα0 hαn hp hp_lim hq hq_lim
  have extract : ∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop →
      (∀ x : Euc N, bubbleV N α x = ∫ y : Euc N, rieszKernel N α (x - y) * bubbleRho N α y) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformly
          (fun n (x : Euc N) =>
            let M := essSup (u (σ (φ n))) volume
            let ℓ := M ^ ((q (σ (φ n)) - 2 * p (σ (φ n))) / α)
            potential ⟨N, α, p (σ (φ n)), q (σ (φ n))⟩ (fun y => v (σ (φ n)) (ℓ • y) / M) x)
          (bubbleV N α) atTop ∧
        Tendsto (fun n => eLpNorm
          (fun x : Euc N =>
            let M := essSup (u (σ (φ n))) volume
            let ℓ := M ^ ((q (σ (φ n)) - 2 * p (σ (φ n))) / α)
            (v (σ (φ n)) (ℓ • x) / M) ^ (p (σ (φ n))) - bubbleRho N α x)
          (ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) + α))) volume) atTop (𝓝 0) ∧
        Tendsto (fun n =>
          (q (σ (φ n)) - 2 * (N : ℝ) * p (σ (φ n)) / ((N : ℝ) + α)) *
            Real.log (essSup (u (σ (φ n))) volume)) atTop (𝓝 0) := fun σ hσ =>
    joint_explicit_subsequence hN hα0 hαn (fun n => hp (σ n)) (hp_lim.comp hσ)
      (fun n => hq (σ n)) (hq_lim.comp hσ) (fun n => hu (σ n))
      (z ∘ σ) (v ∘ σ) (R ∘ σ) (fun n => hW (σ n))
  have h_bubble_pde : ∀ x : Euc N,
      bubbleV N α x = ∫ y : Euc N, rieszKernel N α (x - y) * bubbleRho N α y :=
    (extract id tendsto_id).1
  have hV_loc : TendstoLocallyUniformly
      (fun j (x : Euc N) =>
        let M := essSup (u j) volume
        let ℓ := M ^ ((q j - 2 * p j) / α)
        potential ⟨N, α, p j, q j⟩ (fun y => v j (ℓ • y) / M) x)
      (bubbleV N α) atTop := by
    apply CriticalScale.locallyUniform_of_subsequences
    intro σ hσ
    obtain ⟨_, φ, _, hV, _, _⟩ := extract σ hσ.tendsto_atTop
    exact ⟨φ, hV⟩
  have hρ_Lt : Tendsto
      (fun j => eLpNorm
        (fun x : Euc N =>
          let M := essSup (u j) volume
          let ℓ := M ^ ((q j - 2 * p j) / α)
          (v j (ℓ • x) / M) ^ (p j) - bubbleRho N α x)
        (ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) + α))) volume)
      atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro σ hσ
    obtain ⟨_, φ, _, _, hρ, _⟩ := extract σ hσ
    exact ⟨φ, hρ⟩
  have hlog : Tendsto (fun j => (q j - 2 * (N : ℝ) * p j / ((N : ℝ) + α)) *
      Real.log (essSup (u j) volume)) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro σ hσ
    obtain ⟨_, φ, _, _, _, hlg⟩ := extract σ hσ
    exact ⟨φ, hlg⟩
  exact ⟨⟨z, v, R, hW, hM_pos, hM_top, hlog, hS_top, hV_loc, hρ_Lt, h_edge_lim, h_bubble_pde⟩⟩

end Tf034Case2
