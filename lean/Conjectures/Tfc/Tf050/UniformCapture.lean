import Conjectures.Tfc.Tf049

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TF049
open scoped ENNReal

noncomputable section
namespace TF050

/-! ### Part 0: Basic kernel, measure, and filter helpers -/

private lemma eventually_Ioo_of_tendsto_nhdsWithin_Ioi {f : ℝ → ℝ} {L e : ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 L)) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ α : ℝ, 0 < α → α < d → |f α - L| < e := by
  have h1 := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hf e he)
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨d, hd, fun α hα hαd => ?_⟩
  have hdist : dist α 0 < d := by
    simpa [Real.dist_eq, abs_of_pos hα] using hαd
  have hres := hball hdist hα
  rwa [Real.dist_eq] at hres

private lemma interaction_zeroParameters_q_indep (N : ℕ) (p q₁ q₂ α : ℝ) (v : TF049.X N → ℝ) :
    interaction (zeroParameters N p q₁ α) v = interaction (zeroParameters N p q₂ α) v := by
  unfold interaction potential zeroParameters
  rfl

private lemma actual_absPow_normalizedProfile_eq_rho {N : ℕ} {α p q : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    {u : TF049.X N → ℝ} (hu : TF049.actual N α p q u) :
    absPow p (normalizedProfile (zeroParameters N p q α) u) = TF046Ann.ρ p q u := by
  have hs := (TF049.actual_scale_length_pos hN hp hp2 hq hu).1
  funext x
  have hh := TF046Ann.norm_eq (p := p) (q := q) (a := α) hu.2.2.1 x
  exact congrArg (fun t : ℝ => t ^ p) ((congrArg abs hh).trans
    (abs_of_pos (mul_pos hs (hu.2.2.1 _))))

private lemma actual_rho_memLp_two {N : ℕ} {α p q : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < TF049.bound N p)
    {u : TF049.X N → ℝ} (hu : TF049.actual N α p q u) :
    MemLp (TF046Ann.ρ p q u) 2 volume := by
  have hg : IsGroundState (zeroParameters N p q α) u :=
    (TF049.targetGround_iff_isGroundState hN hp hq hα hαb u).mp hu.1
  have hdata : MemLp (absPow p (normalizedProfile (zeroParameters N p q α) u)) 2 volume :=
    (ground_normalized_density_data hg hq.le).1
  rwa [actual_absPow_normalizedProfile_eq_rho hN hp hp2 hq hu] at hdata

private lemma actual_rho_massL2_eq_integral {N : ℕ} {α p q : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    {u : TF049.X N → ℝ} (hu : TF049.actual N α p q u) :
    massL2 (TF046Ann.ρ p q u) = ∫ x : TF049.X N, (TF046Ann.ρ p q u x) ^ 2 := by
  unfold massL2 lebesgue
  apply integral_congr_ae
  filter_upwards with x
  rw [abs_of_pos (TF049.actual_rho_pos hN hp hp2 hq hu x)]

private lemma actual_rho_massL2_le_one {N : ℕ} {α p q : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < TF049.bound N p)
    {u : TF049.X N → ℝ} (hu : TF049.actual N α p q u) :
    (∫ x : TF049.X N, (TF046Ann.ρ p q u x) ^ 2) ≤ 1 := by
  have hg : IsGroundState (zeroParameters N p q α) u :=
    (TF049.targetGround_iff_isGroundState hN hp hq hα hαb u).mp hu.1
  rw [← actual_rho_massL2_eq_integral hN hp hp2 hq hu,
    ← actual_absPow_normalizedProfile_eq_rho hN hp hp2 hq hu]
  exact (ground_normalized_density_data hg hq.le).2.2

private lemma actual_pot_integrable {N : ℕ} {α p q : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < TF049.bound N p)
    {u : TF049.X N → ℝ} (hu : TF049.actual N α p q u) (x : TF049.X N) :
    Integrable (fun y : TF049.X N => TF049.K N α (x - y) * TF046Ann.ρ p q u y) volume := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hαβ : α < (N : ℝ) * (p - 1) := hαb.trans_le TF049.bound_le_beta
  obtain ⟨ht_pos, ht_le_θ, hθ_le_1⟩ := TF046.theta_range hNpos hp hq hα hαβ
  have hθ_pos : 0 < TF046Ann.θ N p q α := ht_pos.trans_le ht_le_θ
  have hθ_le : TF046Ann.θ N p q α ≤ 1 := hθ_le_1
  have hC_pos : 0 < TF049.Cval N α p q u := TF049.actual_Cval_pos hN hp hp2 hq hα hαb hu
  have hρ_pos : 0 < TF046Ann.ρ p q u x := TF049.actual_rho_pos hN hp hp2 hq hu x
  have hpot_pos : 0 < TF049.pot N α p q u x := by
    rw [TF049.actual_pot_euler hN hp hp2 hq hα hαb hu x]
    have h1 : 0 < TF046Ann.θ N p q α * (TF046Ann.ρ p q u x) ^ (2 / p - 1) :=
      mul_pos hθ_pos (Real.rpow_pos_of_pos hρ_pos _)
    have h2 : 0 ≤ (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u x) ^ (q / p - 1) :=
      mul_nonneg (sub_nonneg.mpr hθ_le) (Real.rpow_nonneg hρ_pos.le _)
    exact mul_pos hC_pos (add_pos_of_pos_of_nonneg h1 h2)
  by_contra hnot
  exact hpot_pos.ne' (integral_undef hnot)

private lemma powCut_nonneg {N : ℕ} (t : ℝ) (s : Set ℝ) (x : TF049.X N) :
    0 ≤ TF046M.powCut N t s x := by
  unfold TF046M.powCut
  split
  · exact le_rfl
  · by_cases hx : ‖x‖ ∈ s
    · rw [Set.indicator_of_mem hx]
      exact Real.rpow_nonneg (norm_nonneg x) _
    · rw [Set.indicator_of_notMem hx]

private lemma powCut_near_integrable {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) :
    Integrable (TF046M.powCut N t (Iio 1)) volume := by
  by_contra hnot
  have hval := TF046M.cut_near hN ht
  have hpos : 0 < TF046M.area N / t := div_pos (TF046M.area_pos hN) ht
  exact hpos.ne' (hval.symm.trans (integral_undef hnot))

private lemma powCut_far_integrable {N : ℕ} (hN : 2 ≤ N) {d : ℝ} (hd : 0 < d) :
    Integrable (TF046M.powCut N (0 - d) (Ici 1)) volume := by
  by_contra hnot
  have hval := TF046M.cut_far hN hd
  have hpos : 0 < TF046M.area N / (d - 0) := div_pos (TF046M.area_pos hN) (by linarith)
  exact hpos.ne' (hval.symm.trans (integral_undef hnot))

private lemma mass_uniform_bound {N : ℕ} {α₀ : ℝ}
    (hN : 2 ≤ N) (hα₀N : α₀ < (N : ℝ)) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → TF046M.mass N α ≤ M₀ := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgm (r : ℝ) (hr : 0 < r) : ContinuousAt Real.Gamma r :=
    (Real.differentiableAt_Gamma (fun n => ne_of_gt
      ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hr))).continuousAt
  have hcont : ContinuousOn (TF046M.mass N) (Icc 0 α₀) := by
    intro a ha
    have ha0 : 0 ≤ a := ha.1
    have ha1 : a ≤ α₀ := ha.2
    have hnum_pos : 0 < ((N : ℝ) - a) / 2 := by linarith
    have hden_pos : 0 < a / 2 + 1 := by linarith
    have hgn_pos : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hNpos)
    have hga_pos : 0 < Real.Gamma (a / 2 + 1) := Real.Gamma_pos_of_pos hden_pos
    have hnum : ContinuousAt (fun t : ℝ => Real.Gamma (((N : ℝ) - t) / 2)) a :=
      (hgm _ hnum_pos).comp (f := fun t : ℝ => ((N : ℝ) - t) / 2)
        (show ContinuousAt (fun t : ℝ => ((N : ℝ) - t) / 2) a by fun_prop)
    have hden : ContinuousAt (fun t : ℝ => Real.Gamma (t / 2 + 1)) a :=
      (hgm _ hden_pos).comp (f := fun t : ℝ => t / 2 + 1)
        (show ContinuousAt (fun t : ℝ => t / 2 + 1) a by fun_prop)
    have hpow : ContinuousAt (fun t : ℝ => (2 : ℝ) ^ t) a :=
      Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)
    have hfull : ContinuousAt (TF046M.mass N) a := by
      unfold TF046M.mass
      exact hnum.div ((continuousAt_const.mul hpow).mul hden) (by positivity)
    exact hfull.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun α hα hαle => ?_⟩
  have hle : ‖TF046M.mass N α‖ ≤ C := hC α ⟨hα.le, hαle⟩
  rw [Real.norm_eq_abs] at hle
  exact ((le_abs_self _).trans hle).trans (le_max_left C 1)

/-! ### Part 1: Uniform Cval -> 1 and L2 mass -> 1 across all q >= q0 -/

private lemma uniform_Cval_and_L2_bounds {N : ℕ} {p q₀ α q : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀)
    (hα : 0 < α) (hαb : α < TF049.bound N p) (hαw : α ≤ alphaZeroWindow N p)
    (hq_ge : q₀ ≤ q) {u : TF049.X N → ℝ} (hu : TF049.actual N α p q u) :
    interaction (zeroParameters N p q₀ α) (ballTrial N) ≤ TF049.Cval N α p q u ∧
    TF049.Cval N α p q u ≤
      kernelMassFactor N α * (∫ x : TF049.X N, (TF046Ann.ρ p q u x) ^ 2) +
        rieszConstant N α * farCost N p (alphaZeroWindow N p) ∧
    (∫ x : TF049.X N, (TF046Ann.ρ p q u x) ^ 2) ≤ 1 := by
  have hq : 2 * p < q := hq₀.trans_le hq_ge
  have hg : IsGroundState (zeroParameters N p q α) u :=
    (TF049.targetGround_iff_isGroundState hN hp hq hα hαb u).mp hu.1
  have hlow : interaction (zeroParameters N p q₀ α) (ballTrial N) ≤ TF049.Cval N α p q u := by
    rw [TF049.actual_Cval_eq_interaction hN hp hp2 hq hu,
      interaction_zeroParameters_q_indep N p q₀ q α (ballTrial N)]
    exact ground_normalized_ball_comparison hg
  have hup : TF049.Cval N α p q u ≤
      kernelMassFactor N α * (∫ x : TF049.X N, (TF046Ann.ρ p q u x) ^ 2) +
        rieszConstant N α * farCost N p (alphaZeroWindow N p) := by
    rw [TF049.actual_Cval_eq_interaction hN hp hp2 hq hu,
      ← actual_rho_massL2_eq_integral hN hp hp2 hq hu,
      ← actual_absPow_normalizedProfile_eq_rho hN hp hp2 hq hu]
    exact ground_normalized_interaction_upper hg hq.le hαw
  exact ⟨hlow, hup, actual_rho_massL2_le_one hN hp hp2 hq hα hαb hu⟩

private lemma uniform_Cval_tendsto {N : ℕ} {p q₀ : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀)
    {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ TF049.bound N p ∧
      ∀ α q : ℝ, 0 < α → α < d → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
        TF049.actual N α p q u → |TF049.Cval N α p q u - 1| < e := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨d₁, hd₁, hball⟩ := eventually_Ioo_of_tendsto_nhdsWithin_Ioi
    (ballTrial_interaction_tendsto hN1 hp hq₀.le) he
  obtain ⟨d₂, hd₂, hup⟩ := eventually_Ioo_of_tendsto_nhdsWithin_Ioi
    (alphaZero_upperEnvelope_tendsto hN1 p) he
  have hw_pos : 0 < alphaZeroWindow N p := alphaZeroWindow_pos hN1 hp
  have hb_pos : 0 < TF049.bound N p := TF049.bound_pos hN hp
  let d : ℝ := min (TF049.bound N p) (min (alphaZeroWindow N p) (min d₁ d₂))
  refine ⟨d, by unfold d; positivity, min_le_left _ _, fun α q hα hαd hq_ge u hu => ?_⟩
  have hαb : α < TF049.bound N p := hαd.trans_le (min_le_left _ _)
  have h1 := hαd.trans_le (min_le_right _ _)
  have hαw : α ≤ alphaZeroWindow N p := (h1.trans_le (min_le_left _ _)).le
  have h2 := h1.trans_le (min_le_right _ _)
  have hαd₁ : α < d₁ := h2.trans_le (min_le_left _ _)
  have hαd₂ : α < d₂ := h2.trans_le (min_le_right _ _)
  obtain ⟨hlow, hupper, hL2⟩ := uniform_Cval_and_L2_bounds hN hp hp2 hq₀ hα hαb hαw hq_ge hu
  have hkm_nn : 0 ≤ kernelMassFactor N α := by
    have hαN : α < (N : ℝ) := hαb.trans_le TF049.bound_le_N
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    unfold kernelMassFactor
    have h1' := Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) - α) / 2 by linarith)
    have h2' := Real.Gamma_pos_of_pos (show 0 < (N : ℝ) / 2 by positivity)
    have h3' := Real.Gamma_pos_of_pos (show 0 < 1 + α / 2 by positivity)
    positivity
  have hC_le_env : TF049.Cval N α p q u ≤
      kernelMassFactor N α + rieszConstant N α * farCost N p (alphaZeroWindow N p) := by
    have hmul : kernelMassFactor N α * (∫ x : TF049.X N, (TF046Ann.ρ p q u x) ^ 2) ≤
        kernelMassFactor N α * 1 := mul_le_mul_of_nonneg_left hL2 hkm_nn
    linarith only [hupper, hmul]
  have hball_e := abs_lt.mp (hball α hα hαd₁)
  have hup_e := abs_lt.mp (hup α hα hαd₂)
  exact abs_lt.mpr ⟨by linarith only [hlow, hball_e.1], by linarith only [hC_le_env, hup_e.2]⟩

private lemma uniform_L2_tendsto {N : ℕ} {p q₀ : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀)
    {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ TF049.bound N p ∧
      ∀ α q : ℝ, 0 < α → α < d → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
        TF049.actual N α p q u →
        1 - e < (∫ x : TF049.X N, (TF046Ann.ρ p q u x) ^ 2) ∧
        (∫ x : TF049.X N, (TF046Ann.ρ p q u x) ^ 2) ≤ 1 := by
  have hN1 : 1 ≤ N := by omega
  have hnum : Tendsto (fun α : ℝ =>
      interaction (zeroParameters N p q₀ α) (ballTrial N) -
        rieszConstant N α * farCost N p (alphaZeroWindow N p)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := ballTrial_interaction_tendsto hN1 hp hq₀.le
    have h2 := (rieszConstant_tendsto_zero hN1).mul_const (farCost N p (alphaZeroWindow N p))
    simpa only [zero_mul, sub_zero] using h1.sub h2
  have hden : Tendsto (kernelMassFactor N) (𝓝[>] 0) (𝓝 1) :=
    (kernelMassFactor_tendsto_zero hN1).mono_left nhdsWithin_le_nhds
  have hquot : Tendsto (fun α : ℝ =>
      (interaction (zeroParameters N p q₀ α) (ballTrial N) -
        rieszConstant N α * farCost N p (alphaZeroWindow N p)) /
        kernelMassFactor N α) (𝓝[>] 0) (𝓝 1) := by
    have h := hnum.div hden one_ne_zero
    rw [div_one] at h
    exact h
  obtain ⟨d₁, hd₁, hq_near⟩ := eventually_Ioo_of_tendsto_nhdsWithin_Ioi hquot he
  have hw_pos : 0 < alphaZeroWindow N p := alphaZeroWindow_pos hN1 hp
  have hb_pos : 0 < TF049.bound N p := TF049.bound_pos hN hp
  let d : ℝ := min (TF049.bound N p) (min (alphaZeroWindow N p) d₁)
  refine ⟨d, by unfold d; positivity, min_le_left _ _, fun α q hα hαd hq_ge u hu => ?_⟩
  have hαb : α < TF049.bound N p := hαd.trans_le (min_le_left _ _)
  have h1 := hαd.trans_le (min_le_right _ _)
  have hαw : α ≤ alphaZeroWindow N p := (h1.trans_le (min_le_left _ _)).le
  have hαd₁ : α < d₁ := h1.trans_le (min_le_right _ _)
  obtain ⟨hlow, hupper, hL2⟩ := uniform_Cval_and_L2_bounds hN hp hp2 hq₀ hα hαb hαw hq_ge hu
  have hkm_pos : 0 < kernelMassFactor N α := by
    have hαN : α < (N : ℝ) := hαb.trans_le TF049.bound_le_N
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    unfold kernelMassFactor
    have h1' := Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) - α) / 2 by linarith)
    have h2' := Real.Gamma_pos_of_pos (show 0 < (N : ℝ) / 2 by positivity)
    have h3' := Real.Gamma_pos_of_pos (show 0 < 1 + α / 2 by positivity)
    positivity
  have hdiv_le : (interaction (zeroParameters N p q₀ α) (ballTrial N) -
      rieszConstant N α * farCost N p (alphaZeroWindow N p)) / kernelMassFactor N α ≤
      ∫ x : TF049.X N, (TF046Ann.ρ p q u x) ^ 2 := by
    rw [div_le_iff₀ hkm_pos]
    linarith only [hlow, hupper]
  have hq_e := (abs_lt.mp (hq_near α hα hαd₁)).1
  exact ⟨by linarith only [hq_e, hdiv_le], hL2⟩

/-! ### Part 2: Uniform potential upper bound, uniform peak -> 1, and peak g bound -/

private lemma young_product_le {m t s : ℝ} (hm : 1 < m) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    t * s ≤ (1 / m) * t ^ m + (1 / (m / (m - 1))) * s ^ (m / (m - 1)) := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let m' : ℝ := m / (m - 1)
  have hm'0 : 0 < m' := div_pos hm0 hm1
  have hw1 : 0 ≤ 1 / m := by positivity
  have hw2 : 0 ≤ 1 / m' := by positivity
  have hsum : 1 / m + 1 / m' = 1 := by
    unfold m'
    field_simp [hm0.ne', hm1.ne']
    ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg ht m) (Real.rpow_nonneg hs m') hsum
  have h1 : (t ^ m) ^ (1 / m) = t := by
    rw [← Real.rpow_mul ht, mul_one_div_cancel hm0.ne', Real.rpow_one]
  have h2 : (s ^ m') ^ (1 / m') = s := by
    rw [← Real.rpow_mul hs, mul_one_div_cancel hm'0.ne', Real.rpow_one]
  rw [h1, h2] at hgm
  exact hgm

private lemma uniform_pot_upper {N : ℕ} {p q₀ : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀) :
    ∃ C_far : ℝ, 0 < C_far ∧
      ∀ α q : ℝ, 0 < α → α ≤ TF049.bound N p / 2 → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
        TF049.actual N α p q u → ∀ x : TF049.X N,
          TF049.pot N α p q u x ≤ TF046M.mass N α * TF046Ann.ρ p q u 0 + C_far * α := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := zero_lt_one.trans hp
  let α₀ : ℝ := TF049.bound N p / 2
  have hα₀_pos : 0 < α₀ := half_pos (TF049.bound_pos hN hp)
  have hα₀_lt_bd : α₀ < TF049.bound N p := half_lt_self (TF049.bound_pos hN hp)
  have hα₀_lt_N : α₀ < (N : ℝ) := hα₀_lt_bd.trans_le TF049.bound_le_N
  let m : ℝ := 2 / p
  have hm1 : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hm0 : 0 < m := zero_lt_one.trans hm1
  let m' : ℝ := m / (m - 1)
  have hm'0 : 0 < m' := div_pos hm0 (sub_pos.mpr hm1)
  have hm'_eq : m' = 2 / (2 - p) := by
    unfold m' m
    field_simp [hp0.ne', (sub_pos.mpr hp2).ne']
  let d_far : ℝ := ((N : ℝ) - α₀) * m' - (N : ℝ)
  have hd_far : 0 < d_far := by
    unfold d_far
    rw [hm'_eq, sub_pos, ← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hp2)]
    have h2α₀ : 2 * α₀ ≤ (N : ℝ) * (p - 1) := by
      have : 2 * α₀ = TF049.bound N p := by unfold α₀; ring
      rw [this]
      exact TF049.bound_le_beta
    nlinarith [hNpos]
  obtain ⟨M₀, hM₀, hmass_bd⟩ := mass_uniform_bound hN hα₀_lt_N
  have harea_pos : 0 < TF046M.area N := TF046M.area_pos hN
  let B_far : ℝ := 1 / m + (1 / m') * (TF046M.area N / d_far)
  have hB_far : 0 < B_far := by unfold B_far; positivity
  let C_far : ℝ := M₀ * (B_far / TF046M.area N)
  refine ⟨C_far, by unfold C_far; positivity, fun α q hα hα_le hq_ge u hu x => ?_⟩
  have hq : 2 * p < q := hq₀.trans_le hq_ge
  have hαb : α < TF049.bound N p := hα_le.trans_lt hα₀_lt_bd
  have hαN : α < (N : ℝ) := hαb.trans_le TF049.bound_le_N
  have ha_pos : ∀ y, 0 < TF046Ann.ρ p q u y := TF049.actual_rho_pos hN hp hp2 hq hu
  have ha_mono : ∀ y z : TF049.X N, ‖y‖ ≤ ‖z‖ → TF046Ann.ρ p q u z ≤ TF046Ann.ρ p q u y :=
    fun y z hyz => TF049.actual_rho_mono hN hp hp2 hq hu hyz
  have ha_m : (∫ y : TF049.X N, (TF046Ann.ρ p q u y) ^ m) = 1 :=
    (TF049.actual_scale_length_pos hN hp hp2 hq hu).2.2.1
  have ha_m_int : Integrable (fun y : TF049.X N => (TF046Ann.ρ p q u y) ^ m) volume :=
    integrable_of_integral_eq_one ha_m
  have hpot_int : Integrable (fun y : TF049.X N => TF049.K N α (x - y) * TF046Ann.ρ p q u y) volume :=
    actual_pot_integrable hN hp hp2 hq hα hαb hu x
  have hcoeff_pos : 0 < TF046M.coeff N α := by
    unfold TF046M.coeff
    have h1 := Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) - α) / 2 by linarith)
    have h2 := Real.Gamma_pos_of_pos (show 0 < α / 2 by positivity)
    positivity
  let S_near : Set (TF049.X N) := {y : TF049.X N | ‖x - y‖ < 1}
  have hS_near : MeasurableSet S_near :=
    measurableSet_preimage (measurable_norm.comp (measurable_const.sub measurable_id)) measurableSet_Iio
  have hsplit : TF049.pot N α p q u x =
      (∫ y in S_near, TF049.K N α (x - y) * TF046Ann.ρ p q u y) +
      (∫ y in S_nearᶜ, TF049.K N α (x - y) * TF046Ann.ρ p q u y) :=
    (integral_add_compl hS_near hpot_int).symm
  -- Near part: ‖x - y‖ < 1
  have hnear_int_base : Integrable (fun y : TF049.X N => TF046M.powCut N α (Iio 1) (x - y)) volume :=
    (powCut_near_integrable hN hα).comp_sub_left x
  have hnear_part : (∫ y in S_near, TF049.K N α (x - y) * TF046Ann.ρ p q u y) ≤
      TF046M.mass N α * TF046Ann.ρ p q u 0 := by
    let g_near : TF049.X N → ℝ :=
      fun y => (TF046Ann.ρ p q u 0 * TF046M.coeff N α) * TF046M.powCut N α (Iio 1) (x - y)
    have hg_int : Integrable g_near volume := hnear_int_base.const_mul _
    calc
      (∫ y in S_near, TF049.K N α (x - y) * TF046Ann.ρ p q u y)
        ≤ ∫ y in S_near, g_near y := by
          refine setIntegral_mono_on hpot_int.integrableOn hg_int.integrableOn hS_near fun y hy => ?_
          have hK_eq : TF049.K N α (x - y) =
              TF046M.coeff N α * TF046M.powCut N α (Iio 1) (x - y) := by
            change TF046.riesz N α (x - y) = _
            unfold TF046.riesz TF046M.coeff TF046M.powCut
            by_cases hxy : x - y = 0
            · simp [hxy]
            · simp only [hxy, ite_false, Set.indicator_of_mem (show ‖x - y‖ ∈ Iio (1 : ℝ) from hy)]
          have hK_nn : 0 ≤ TF049.K N α (x - y) := TF046S.riesz_pos hα hαN (x - y)
          have hρ_le : TF046Ann.ρ p q u y ≤ TF046Ann.ρ p q u 0 := ha_mono 0 y (by simp)
          calc
            TF049.K N α (x - y) * TF046Ann.ρ p q u y
              ≤ TF049.K N α (x - y) * TF046Ann.ρ p q u 0 := mul_le_mul_of_nonneg_left hρ_le hK_nn
            _ = g_near y := by unfold g_near; rw [hK_eq]; ring
      _ ≤ ∫ y : TF049.X N, g_near y := setIntegral_le_integral hg_int
          (.of_forall fun y => mul_nonneg (mul_nonneg (ha_pos 0).le hcoeff_pos.le)
            (powCut_nonneg α (Iio 1) (x - y)))
      _ = (TF046Ann.ρ p q u 0 * TF046M.coeff N α) *
            ∫ y : TF049.X N, TF046M.powCut N α (Iio 1) (x - y) := integral_const_mul _ _
      _ = (TF046Ann.ρ p q u 0 * TF046M.coeff N α) * (TF046M.area N / α) := by
          rw [integral_sub_left_eq_self (TF046M.powCut N α (Iio 1)) volume x, TF046M.cut_near hN hα]
      _ = TF046M.mass N α * TF046Ann.ρ p q u 0 := by
          have hac := TF046M.area_coeff hN hα
          have h1 : (TF046Ann.ρ p q u 0 * TF046M.coeff N α) * (TF046M.area N / α) =
              TF046Ann.ρ p q u 0 * ((TF046M.coeff N α * TF046M.area N) / α) := by ring
          rw [h1, hac, mul_div_cancel_left₀ _ hα.ne', mul_comm]
  -- Far part: 1 ≤ ‖x - y‖
  have hfar_int_base : Integrable (fun y : TF049.X N => TF046M.powCut N (0 - d_far) (Ici 1) (x - y)) volume :=
    (powCut_far_integrable hN hd_far).comp_sub_left x
  have hfar_part : (∫ y in S_nearᶜ, TF049.K N α (x - y) * TF046Ann.ρ p q u y) ≤ C_far * α := by
    let g_far : TF049.X N → ℝ := fun y =>
      TF046M.coeff N α * ((1 / m) * (TF046Ann.ρ p q u y) ^ m +
        (1 / m') * TF046M.powCut N (0 - d_far) (Ici 1) (x - y))
    have hg_far_int : Integrable g_far volume :=
      ((ha_m_int.const_mul (1 / m)).add (hfar_int_base.const_mul (1 / m'))).const_mul (TF046M.coeff N α)
    have hpt : ∀ y ∈ S_nearᶜ, TF049.K N α (x - y) * TF046Ann.ρ p q u y ≤ g_far y := by
      intro y hy
      have hge1 : 1 ≤ ‖x - y‖ := le_of_not_gt hy
      have hne0 : x - y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hge1
        linarith
      have hK_eq : TF049.K N α (x - y) = TF046M.coeff N α * ‖x - y‖ ^ (α - (N : ℝ)) := by
        change TF046.riesz N α (x - y) = _
        unfold TF046.riesz TF046M.coeff
        simp [hne0]
      have hα_le' : α ≤ α₀ := hα_le
      have hpow_le : ‖x - y‖ ^ (α - (N : ℝ)) ≤ ‖x - y‖ ^ (α₀ - (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (sub_le_sub_right hα_le' _)
      have hyoung := young_product_le hm1 (ha_pos y).le (Real.rpow_nonneg (norm_nonneg (x - y)) (α₀ - (N : ℝ)))
      have hpow_cut : (‖x - y‖ ^ (α₀ - (N : ℝ))) ^ m' =
          TF046M.powCut N (0 - d_far) (Ici 1) (x - y) := by
        rw [← Real.rpow_mul (norm_nonneg (x - y))]
        unfold TF046M.powCut
        simp only [hne0, ite_false, Set.indicator_of_mem (show ‖x - y‖ ∈ Ici (1 : ℝ) from hge1)]
        congr 1
        unfold d_far
        ring
      rw [hpow_cut] at hyoung
      dsimp only [g_far]
      rw [hK_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hcoeff_pos.le
      calc
        ‖x - y‖ ^ (α - (N : ℝ)) * TF046Ann.ρ p q u y
          = TF046Ann.ρ p q u y * ‖x - y‖ ^ (α - (N : ℝ)) := mul_comm _ _
        _ ≤ TF046Ann.ρ p q u y * ‖x - y‖ ^ (α₀ - (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (ha_pos y).le
        _ ≤ (1 / m) * (TF046Ann.ρ p q u y) ^ m +
            (1 / m') * TF046M.powCut N (0 - d_far) (Ici 1) (x - y) := hyoung
    have hcoeff_le : TF046M.coeff N α * B_far ≤ C_far * α := by
      have hac : TF046M.coeff N α = α * TF046M.mass N α / TF046M.area N := by
        rw [eq_div_iff harea_pos.ne']
        exact TF046M.area_coeff hN hα
      have hm_le : TF046M.mass N α ≤ M₀ := hmass_bd α hα hα_le
      rw [hac]
      unfold C_far
      have h1 : α * TF046M.mass N α / TF046M.area N * B_far =
          TF046M.mass N α * (B_far / TF046M.area N * α) := by ring
      have h2 : M₀ * (B_far / TF046M.area N) * α =
          M₀ * (B_far / TF046M.area N * α) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right hm_le (by positivity)
    calc
      (∫ y in S_nearᶜ, TF049.K N α (x - y) * TF046Ann.ρ p q u y)
        ≤ ∫ y in S_nearᶜ, g_far y :=
          setIntegral_mono_on hpot_int.integrableOn hg_far_int.integrableOn hS_near.compl hpt
      _ ≤ ∫ y : TF049.X N, g_far y := setIntegral_le_integral hg_far_int
          (.of_forall fun y => mul_nonneg hcoeff_pos.le
            (add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (ha_pos y).le m))
              (mul_nonneg (by positivity) (powCut_nonneg (0 - d_far) (Ici 1) (x - y)))))
      _ = TF046M.coeff N α * ((1 / m) * (∫ y : TF049.X N, (TF046Ann.ρ p q u y) ^ m) +
            (1 / m') * (∫ y : TF049.X N, TF046M.powCut N (0 - d_far) (Ici 1) (x - y))) := by
          dsimp only [g_far]
          rw [integral_const_mul, integral_add (ha_m_int.const_mul _) (hfar_int_base.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = TF046M.coeff N α * B_far := by
          rw [ha_m, mul_one,
            integral_sub_left_eq_self (TF046M.powCut N (0 - d_far) (Ici 1)) volume x,
            TF046M.cut_far hN hd_far, sub_zero]
      _ ≤ C_far * α := hcoeff_le
  rw [hsplit]
  exact add_le_add hnear_part hfar_part

private lemma uniform_slope_lower {N : ℕ} {p q₀ α q : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hq₀ : 2 * p < q₀)
    (hα_le : α ≤ (N : ℝ) * (2 - 2 / p) * (q₀ / p - 2) / (2 * (2 / p) * (q₀ / p)))
    (hq_ge : q₀ ≤ q) :
    (2 - 2 / p) * (q₀ / p - 2) / 4 ≤
      TF046Ann.θ N p q α * (2 / p - 2) + (1 - TF046Ann.θ N p q α) * (q / p - 2) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq : 2 * p < q := hq₀.trans_le hq_ge
  have hq2 : 0 < q - 2 := by linarith
  let m : ℝ := 2 / p
  let n₀ : ℝ := q₀ / p
  let n : ℝ := q / p
  have hm_lt2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hm_pos : 0 < m := div_pos two_pos hp0
  have hn₀_gt2 : 2 < n₀ := (lt_div_iff₀ hp0).mpr hq₀
  have hn₀_pos : 0 < n₀ := by linarith
  have hn_ge : n₀ ≤ n := div_le_div_of_nonneg_right hq_ge hp0.le
  have hident : TF046Ann.θ N p q α * (2 / p - 2) + (1 - TF046Ann.θ N p q α) * (q / p - 2) =
      ((2 - m) * (n - 2) - m * n * (α / (N : ℝ))) / 2 := by
    unfold TF046Ann.θ m n
    field_simp [hNpos.ne', hp0.ne', hq2.ne']
    ring
  rw [hident]
  have hαN_le : α / (N : ℝ) ≤ (2 - m) * (n₀ - 2) / (2 * m * n₀) := by
    rw [div_le_iff₀ hNpos]
    have hrew : (2 - m) * (n₀ - 2) / (2 * m * n₀) * (N : ℝ) =
        (N : ℝ) * (2 - m) * (n₀ - 2) / (2 * m * n₀) := by ring
    rw [hrew]
    exact hα_le
  have hcoef : m * (α / (N : ℝ)) ≤ (2 - m) * (n₀ - 2) / (2 * n₀) := by
    have hmul := mul_le_mul_of_nonneg_left hαN_le hm_pos.le
    have hsimp : m * ((2 - m) * (n₀ - 2) / (2 * m * n₀)) = (2 - m) * (n₀ - 2) / (2 * n₀) := by
      field_simp [hm_pos.ne', hn₀_pos.ne']
    rwa [hsimp] at hmul
  have hpos_slope : (2 - m) * (n₀ + 2) / (2 * n₀) ≤ (2 - m) - m * (α / (N : ℝ)) := by
    have heq : (2 - m) - (2 - m) * (n₀ - 2) / (2 * n₀) = (2 - m) * (n₀ + 2) / (2 * n₀) := by
      field_simp [hn₀_pos.ne']
      ring
    linarith only [hcoef, heq]
  have hpos_rhs : 0 ≤ (2 - m) * (n₀ + 2) / (2 * n₀) := by
    have h1 : 0 < 2 - m := sub_pos.mpr hm_lt2
    positivity
  have hstep1 : n₀ * ((2 - m) * (n₀ + 2) / (2 * n₀)) ≤ n * ((2 - m) - m * (α / (N : ℝ))) :=
    mul_le_mul hn_ge hpos_slope hpos_rhs (by linarith)
  have hsimp2 : n₀ * ((2 - m) * (n₀ + 2) / (2 * n₀)) = (2 - m) * (n₀ + 2) / 2 := by
    field_simp [hn₀_pos.ne']
  rw [hsimp2] at hstep1
  change (2 - m) * (n₀ - 2) / 4 ≤ ((2 - m) * (n - 2) - m * n * (α / (N : ℝ))) / 2
  have hrew : (2 - m) * (n - 2) - m * n * (α / (N : ℝ)) =
      n * ((2 - m) - m * (α / (N : ℝ))) - 2 * (2 - m) := by ring
  rw [hrew]
  linarith only [hstep1]

private lemma uniform_peak_tendsto {N : ℕ} {p q₀ : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀)
    {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ TF049.bound N p ∧
      ∀ α q : ℝ, 0 < α → α < d → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
        TF049.actual N α p q u → |TF046Ann.ρ p q u 0 - 1| < e := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : 1 ≤ N := by omega
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm_lt2 : 2 / p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hm_pos : 0 < 2 / p := div_pos two_pos hp0
  have hn₀_gt2 : 2 < q₀ / p := (lt_div_iff₀ hp0).mpr hq₀
  let μ₀ : ℝ := (2 - 2 / p) * (q₀ / p - 2) / 4
  have hμ₀ : 0 < μ₀ := div_pos (mul_pos (sub_pos.mpr hm_lt2) (sub_pos.mpr hn₀_gt2)) (by norm_num)
  let α_slope : ℝ := (N : ℝ) * (2 - 2 / p) * (q₀ / p - 2) / (2 * (2 / p) * (q₀ / p))
  have hα_slope : 0 < α_slope := by
    unfold α_slope
    have h1 : 0 < 2 - 2 / p := sub_pos.mpr hm_lt2
    have h2 : 0 < q₀ / p - 2 := sub_pos.mpr hn₀_gt2
    have h3 : 0 < q₀ / p := by linarith
    positivity
  obtain ⟨C_far, hC_far, hpot_up⟩ := uniform_pot_upper hN hp hp2 hq₀
  obtain ⟨d_C, hd_C, _, hC_near⟩ := uniform_Cval_tendsto hN hp hp2 hq₀ (by norm_num : (0 : ℝ) < 1 / 2)
  let capFn : ℝ → ℝ := fun α =>
    Real.exp (max (TF046M.mass N α + C_far * α -
      interaction (zeroParameters N p q₀ α) (ballTrial N)) 0 / ((1 / 2) * μ₀))
  have hcap_tendsto : Tendsto capFn (𝓝[>] 0) (𝓝 1) := by
    have hm_t : Tendsto (TF046M.mass N) (𝓝[>] 0) (𝓝 1) :=
      (TF046M.mass_at_zero hN).mono_left nhdsWithin_le_nhds
    have hfar_t : Tendsto (fun α : ℝ => C_far * α) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul C_far
    have hball_t : Tendsto (fun α : ℝ => interaction (zeroParameters N p q₀ α) (ballTrial N))
        (𝓝[>] 0) (𝓝 1) := ballTrial_interaction_tendsto hN1 hp hq₀.le
    have hdiff : Tendsto (fun α : ℝ => TF046M.mass N α + C_far * α -
        interaction (zeroParameters N p q₀ α) (ballTrial N)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [add_zero, sub_self] using (hm_t.add hfar_t).sub hball_t
    have hmax : Tendsto (fun α : ℝ => max (TF046M.mass N α + C_far * α -
        interaction (zeroParameters N p q₀ α) (ballTrial N)) 0) (𝓝[>] 0) (𝓝 0) := by
      simpa only [max_self] using hdiff.max (tendsto_const_nhds (x := (0 : ℝ)))
    have hdiv : Tendsto (fun α : ℝ => max (TF046M.mass N α + C_far * α -
        interaction (zeroParameters N p q₀ α) (ballTrial N)) 0 / ((1 / 2) * μ₀)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_div] using hmax.div_const ((1 / 2) * μ₀)
    simpa only [Real.exp_zero] using hdiv.rexp
  obtain ⟨d_cap, hd_cap, hcap_near⟩ := eventually_Ioo_of_tendsto_nhdsWithin_Ioi hcap_tendsto he
  have hw_pos : 0 < alphaZeroWindow N p := alphaZeroWindow_pos hN1 hp
  have hb_pos : 0 < TF049.bound N p := TF049.bound_pos hN hp
  let d : ℝ := min (TF049.bound N p / 2)
    (min (alphaZeroWindow N p) (min α_slope (min d_C d_cap)))
  have hd_pos : 0 < d := by unfold d; positivity
  have hd_le : d ≤ TF049.bound N p := (min_le_left _ _).trans (by linarith)
  refine ⟨d, hd_pos, hd_le, fun α q hα hαd hq_ge u hu => ?_⟩
  have hq : 2 * p < q := hq₀.trans_le hq_ge
  have hα_half : α ≤ TF049.bound N p / 2 := (hαd.trans_le (min_le_left _ _)).le
  have hαb : α < TF049.bound N p := hα_half.trans_lt (half_lt_self hb_pos)
  have h1 := hαd.trans_le (min_le_right _ _)
  have hαw : α ≤ alphaZeroWindow N p := (h1.trans_le (min_le_left _ _)).le
  have h2 := h1.trans_le (min_le_right _ _)
  have hαsl : α ≤ α_slope := (h2.trans_le (min_le_left _ _)).le
  have h3 := h2.trans_le (min_le_right _ _)
  have hαdC : α < d_C := h3.trans_le (min_le_left _ _)
  have hαcap : α < d_cap := h3.trans_le (min_le_right _ _)
  have hH_ge : 1 ≤ TF046Ann.ρ p q u 0 := by
    have hm_lt_n : 2 / p < q / p := hm_lt2.trans (hn₀_gt2.trans_le (div_le_div_of_nonneg_right hq_ge hp0.le))
    have hnorm := TF049.actual_scale_length_pos hN hp hp2 hq hu
    exact TF046P.one_le_peak hm_lt_n (TF049.actual_rho_pos hN hp hp2 hq hu)
      (fun x y hxy => TF049.actual_rho_mono hN hp hp2 hq hu hxy) hnorm.2.2.1 hnorm.2.2.2
  have hH_pos : 0 < TF046Ann.ρ p q u 0 := zero_lt_one.trans_le hH_ge
  have hC_ge_half : (1 / 2 : ℝ) < TF049.Cval N α p q u := by
    have h := (abs_lt.mp (hC_near α q hα hαdC hq_ge u hu)).1
    linarith only [h]
  have hC_pos : 0 < TF049.Cval N α p q u := by linarith only [hC_ge_half]
  have hC_ge_ball : interaction (zeroParameters N p q₀ α) (ballTrial N) ≤ TF049.Cval N α p q u :=
    (uniform_Cval_and_L2_bounds hN hp hp2 hq₀ hα hαb hαw hq_ge hu).1
  have hpot0 : TF049.pot N α p q u 0 ≤
      TF046Ann.ρ p q u 0 * (TF046M.mass N α + C_far * α) := by
    have h0 := hpot_up α q hα hα_half hq_ge u hu 0
    have hcf : C_far * α ≤ TF046Ann.ρ p q u 0 * (C_far * α) :=
      le_mul_of_one_le_left (by positivity) hH_ge
    linarith only [h0, hcf]
  have hαβ : α < (N : ℝ) * (p - 1) := hαb.trans_le TF049.bound_le_beta
  obtain ⟨ht_pos, ht_le_θ, hθ_le_1⟩ := TF046.theta_range hNpos hp hq hα hαβ
  have hθ0 : 0 ≤ TF046Ann.θ N p q α := (ht_pos.trans_le ht_le_θ).le
  have hθ1 : TF046Ann.θ N p q α ≤ 1 := hθ_le_1
  have hμ_ge : μ₀ ≤ TF046Ann.θ N p q α * (2 / p - 2) + (1 - TF046Ann.θ N p q α) * (q / p - 2) :=
    uniform_slope_lower hN hp hq₀ hαsl hq_ge
  have hμ_pos : 0 < TF046Ann.θ N p q α * (2 / p - 2) + (1 - TF046Ann.θ N p q α) * (q / p - 2) :=
    hμ₀.trans_le hμ_ge
  have heuler0 : TF049.Cval N α p q u *
      (TF046Ann.θ N p q α * (TF046Ann.ρ p q u 0) ^ (2 / p - 1) +
        (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u 0) ^ (q / p - 1)) ≤
      TF046Ann.ρ p q u 0 * (TF046M.mass N α + C_far * α) := by
    rw [← TF049.actual_pot_euler hN hp hp2 hq hα hαb hu 0]
    exact hpot0
  have hH_le_exp := TF046P.scalar hH_pos hθ0 hθ1 hC_pos hμ_pos heuler0
  have hexp_le : (TF046M.mass N α + C_far * α - TF049.Cval N α p q u) /
      (TF049.Cval N α p q u *
        (TF046Ann.θ N p q α * (2 / p - 2) + (1 - TF046Ann.θ N p q α) * (q / p - 2))) ≤
      max (TF046M.mass N α + C_far * α -
        interaction (zeroParameters N p q₀ α) (ballTrial N)) 0 / ((1 / 2) * μ₀) := by
    have hnum_le : TF046M.mass N α + C_far * α - TF049.Cval N α p q u ≤
        max (TF046M.mass N α + C_far * α -
          interaction (zeroParameters N p q₀ α) (ballTrial N)) 0 :=
      (by linarith only [hC_ge_ball] :
        TF046M.mass N α + C_far * α - TF049.Cval N α p q u ≤
          TF046M.mass N α + C_far * α - interaction (zeroParameters N p q₀ α) (ballTrial N)).trans
        (le_max_left _ _)
    have hden_ge : (1 / 2) * μ₀ ≤ TF049.Cval N α p q u *
        (TF046Ann.θ N p q α * (2 / p - 2) + (1 - TF046Ann.θ N p q α) * (q / p - 2)) :=
      mul_le_mul hC_ge_half.le hμ_ge hμ₀.le hC_pos.le
    calc
      (TF046M.mass N α + C_far * α - TF049.Cval N α p q u) /
          (TF049.Cval N α p q u *
            (TF046Ann.θ N p q α * (2 / p - 2) + (1 - TF046Ann.θ N p q α) * (q / p - 2)))
        ≤ max (TF046M.mass N α + C_far * α -
            interaction (zeroParameters N p q₀ α) (ballTrial N)) 0 /
          (TF049.Cval N α p q u *
            (TF046Ann.θ N p q α * (2 / p - 2) + (1 - TF046Ann.θ N p q α) * (q / p - 2))) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hC_pos hμ_pos).le
      _ ≤ max (TF046M.mass N α + C_far * α -
            interaction (zeroParameters N p q₀ α) (ballTrial N)) 0 / ((1 / 2) * μ₀) :=
          div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hden_ge
  have hH_le_cap : TF046Ann.ρ p q u 0 ≤ capFn α :=
    hH_le_exp.trans (Real.exp_le_exp.mpr hexp_le)
  have hcap_lt : capFn α - 1 < e := (abs_lt.mp (hcap_near α hα hαcap)).2
  exact abs_lt.mpr ⟨by linarith only [hH_ge, he], by linarith only [hH_le_cap, hcap_lt]⟩

private lemma uniform_peak_g_bound {N : ℕ} {p q₀ : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀) :
    ∃ d_g K_g : ℝ, 0 < d_g ∧ d_g ≤ TF049.bound N p ∧ 0 < K_g ∧
      ∀ α q : ℝ, 0 < α → α < d_g → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
        TF049.actual N α p q u →
        TF046Ann.θ N p q α * (TF046Ann.ρ p q u 0) ^ (2 / p - 1) +
          (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u 0) ^ (q / p - 1) ≤ K_g := by
  obtain ⟨C_far, hC_far, hpot_up⟩ := uniform_pot_upper hN hp hp2 hq₀
  obtain ⟨d_C, hd_C, _, hC_near⟩ := uniform_Cval_tendsto hN hp hp2 hq₀ (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨d_H, hd_H, _, hH_near⟩ := uniform_peak_tendsto hN hp hp2 hq₀ (by norm_num : (0 : ℝ) < 1)
  obtain ⟨d_m, hd_m, hm_near⟩ := eventually_Ioo_of_tendsto_nhdsWithin_Ioi
    ((TF046M.mass_at_zero hN).mono_left nhdsWithin_le_nhds) (by norm_num : (0 : ℝ) < 1)
  have hb_pos : 0 < TF049.bound N p := TF049.bound_pos hN hp
  let d_g : ℝ := min (TF049.bound N p / 2) (min d_C (min d_H (min d_m (1 / C_far))))
  refine ⟨d_g, 10, by unfold d_g; positivity, (min_le_left _ _).trans (by linarith), by norm_num, ?_⟩
  intro α q hα hαd hq_ge u hu
  have hq : 2 * p < q := hq₀.trans_le hq_ge
  have hα_half : α ≤ TF049.bound N p / 2 := (hαd.trans_le (min_le_left _ _)).le
  have hαb : α < TF049.bound N p := hα_half.trans_lt (half_lt_self hb_pos)
  have h1 := hαd.trans_le (min_le_right _ _)
  have hαC : α < d_C := h1.trans_le (min_le_left _ _)
  have h2 := h1.trans_le (min_le_right _ _)
  have hαH : α < d_H := h2.trans_le (min_le_left _ _)
  have h3 := h2.trans_le (min_le_right _ _)
  have hαm : α < d_m := h3.trans_le (min_le_left _ _)
  have hαf : α < 1 / C_far := h3.trans_le (min_le_right _ _)
  have hC_ge : (1 / 2 : ℝ) < TF049.Cval N α p q u := by
    have := (abs_lt.mp (hC_near α q hα hαC hq_ge u hu)).1
    linarith only [this]
  have hH_le : TF046Ann.ρ p q u 0 ≤ 2 := by
    have := (abs_lt.mp (hH_near α q hα hαH hq_ge u hu)).2
    linarith only [this]
  have hm_le : TF046M.mass N α ≤ 2 := by
    have := (abs_lt.mp (hm_near α hα hαm)).2
    linarith only [this]
  have hcf_le : C_far * α ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hαf.le hC_far.le
    rwa [mul_one_div_cancel hC_far.ne'] at this
  have hpot0 := hpot_up α q hα hα_half hq_ge u hu 0
  have hpot_le5 : TF049.pot N α p q u 0 ≤ 5 := by
    have hH_nn : 0 ≤ TF046Ann.ρ p q u 0 := (TF049.actual_rho_pos hN hp hp2 hq hu 0).le
    have hm_nn : 0 ≤ TF046M.mass N α := by
      have hαN : α < (N : ℝ) := hαb.trans_le TF049.bound_le_N
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      unfold TF046M.mass
      have h1' := Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) - α) / 2 by linarith)
      have h2' := Real.Gamma_pos_of_pos (show 0 < (N : ℝ) / 2 by positivity)
      have h3' := Real.Gamma_pos_of_pos (show 0 < α / 2 + 1 by positivity)
      positivity
    have hprod : TF046M.mass N α * TF046Ann.ρ p q u 0 ≤ 2 * 2 :=
      mul_le_mul hm_le hH_le hH_nn (by norm_num)
    linarith only [hpot0, hprod, hcf_le]
  have heuler := TF049.actual_pot_euler hN hp hp2 hq hα hαb hu 0
  have hg_nn : 0 ≤ TF046Ann.θ N p q α * (TF046Ann.ρ p q u 0) ^ (2 / p - 1) +
      (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u 0) ^ (q / p - 1) := by
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    obtain ⟨ht_pos, ht_le_θ, hθ_le_1⟩ :=
      TF046.theta_range hNpos hp hq hα (hαb.trans_le TF049.bound_le_beta)
    have hρ0 := (TF049.actual_rho_pos hN hp hp2 hq hu 0).le
    have h1' : 0 ≤ TF046Ann.θ N p q α := (ht_pos.trans_le ht_le_θ).le
    have h2' : 0 ≤ 1 - TF046Ann.θ N p q α := sub_nonneg.mpr hθ_le_1
    exact add_nonneg (mul_nonneg h1' (Real.rpow_nonneg hρ0 _))
      (mul_nonneg h2' (Real.rpow_nonneg hρ0 _))
  rw [heuler] at hpot_le5
  nlinarith only [hC_ge, hg_nn, hpot_le5]

/-! ### Part 3: Uniform L2 convergence to ballTrial via Helly extraction -/

private lemma strict_young_two {m n₀ t : ℝ} (hm1 : 1 < m) (hm2 : m < 2) (hn₀ : 2 < n₀)
    (ht : 0 ≤ t) :
    let τ : ℝ := (n₀ - 2) / (n₀ - m)
    t ^ 2 ≤ τ * t ^ m + (1 - τ) * t ^ n₀ ∧
    (τ * t ^ m + (1 - τ) * t ^ n₀ = t ^ 2 → t = 0 ∨ t = 1) := by
  intro τ
  have hnm : 0 < n₀ - m := by linarith
  have hτ_pos : 0 < τ := div_pos (by linarith) hnm
  have h1τ_pos : 0 < 1 - τ := by
    unfold τ
    rw [sub_pos, div_lt_one hnm]
    linarith
  have hbal : τ * m + (1 - τ) * n₀ = 2 := by
    unfold τ
    field_simp [hnm.ne']
    ring
  have hle : t ^ 2 ≤ τ * t ^ m + (1 - τ) * t ^ n₀ := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hτ_pos.le h1τ_pos.le
      (Real.rpow_nonneg ht m) (Real.rpow_nonneg ht n₀) (by ring : τ + (1 - τ) = 1)
    have hprod : (t ^ m) ^ τ * (t ^ n₀) ^ (1 - τ) = t ^ 2 := by
      rw [← Real.rpow_mul ht, ← Real.rpow_mul ht,
        ← Real.rpow_add_of_nonneg ht (mul_nonneg (by linarith) hτ_pos.le)
          (mul_nonneg (by linarith) h1τ_pos.le)]
      have hexp : m * τ + n₀ * (1 - τ) = 2 := by linarith only [hbal]
      rw [hexp, Real.rpow_two]
    rwa [hprod] at hgm
  refine ⟨hle, fun heq => ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact Or.inl rfl
  · right
    by_contra ht_ne1
    have hlog_ne : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht_pos ht_ne1
    have h1 : (m - 2) * Real.log t + 1 < Real.exp ((m - 2) * Real.log t) :=
      Real.add_one_lt_exp (mul_ne_zero (by linarith) hlog_ne)
    have h2 : (n₀ - 2) * Real.log t + 1 < Real.exp ((n₀ - 2) * Real.log t) :=
      Real.add_one_lt_exp (mul_ne_zero (by linarith) hlog_ne)
    have he1 : Real.exp ((m - 2) * Real.log t) = t ^ (m - 2) := by
      rw [mul_comm, Real.rpow_def_of_pos ht_pos]
    have he2 : Real.exp ((n₀ - 2) * Real.log t) = t ^ (n₀ - 2) := by
      rw [mul_comm, Real.rpow_def_of_pos ht_pos]
    rw [he1] at h1
    rw [he2] at h2
    have hcomb : τ * ((m - 2) * Real.log t + 1) + (1 - τ) * ((n₀ - 2) * Real.log t + 1) <
        τ * t ^ (m - 2) + (1 - τ) * t ^ (n₀ - 2) :=
      by exact add_lt_add (mul_lt_mul_of_pos_left h1 hτ_pos) (mul_lt_mul_of_pos_left h2 h1τ_pos)
    have hlhs : τ * ((m - 2) * Real.log t + 1) + (1 - τ) * ((n₀ - 2) * Real.log t + 1) = 1 := by
      have : τ * ((m - 2) * Real.log t + 1) + (1 - τ) * ((n₀ - 2) * Real.log t + 1) =
          1 + (τ * m + (1 - τ) * n₀ - 2) * Real.log t := by ring
      rw [this, hbal]
      ring
    rw [hlhs] at hcomb
    have hmul := mul_lt_mul_of_pos_left hcomb (sq_pos_of_pos ht_pos)
    have hrhs : t ^ 2 * (τ * t ^ (m - 2) + (1 - τ) * t ^ (n₀ - 2)) =
        τ * t ^ m + (1 - τ) * t ^ n₀ := by
      have hm_eq : t ^ 2 * t ^ (m - 2) = t ^ m := by
        rw [← Real.rpow_two, ← Real.rpow_add ht_pos, add_sub_cancel]
      have hn_eq : t ^ 2 * t ^ (n₀ - 2) = t ^ n₀ := by
        rw [← Real.rpow_two, ← Real.rpow_add ht_pos, add_sub_cancel]
      calc
        t ^ 2 * (τ * t ^ (m - 2) + (1 - τ) * t ^ (n₀ - 2))
          = τ * (t ^ 2 * t ^ (m - 2)) + (1 - τ) * (t ^ 2 * t ^ (n₀ - 2)) := by ring
        _ = τ * t ^ m + (1 - τ) * t ^ n₀ := by rw [hm_eq, hn_eq]
    rw [mul_one, hrhs] at hmul
    exact hmul.ne' heq

private lemma interp_moment_le_one {N : ℕ} {m n₀ n : ℝ} {a : TF049.X N → ℝ}
    (hm0 : 0 < m) (hmn₀ : m < n₀) (hn₀n : n₀ ≤ n)
    (hcont : Continuous a) (hpos : ∀ x, 0 < a x)
    (hm_int : (∫ x, (a x) ^ m) = 1) (hn_int : (∫ x, (a x) ^ n) = 1) :
    Integrable (fun x => (a x) ^ n₀) volume ∧ (∫ x, (a x) ^ n₀) ≤ 1 := by
  have hnm : 0 < n - m := by linarith
  let τ : ℝ := (n - n₀) / (n - m)
  have hτ_nn : 0 ≤ τ := div_nonneg (sub_nonneg.mpr hn₀n) hnm.le
  have h1τ_nn : 0 ≤ 1 - τ := by
    unfold τ
    rw [sub_nonneg, div_le_one hnm]
    linarith
  have hbal : τ * m + (1 - τ) * n = n₀ := by
    unfold τ
    field_simp [hnm.ne']
    ring
  have hpt : ∀ x, (a x) ^ n₀ ≤ τ * (a x) ^ m + (1 - τ) * (a x) ^ n := by
    intro x
    have hgm := Real.geom_mean_le_arith_mean2_weighted hτ_nn h1τ_nn
      (Real.rpow_nonneg (hpos x).le m) (Real.rpow_nonneg (hpos x).le n)
      (by ring : τ + (1 - τ) = 1)
    have hprod : ((a x) ^ m) ^ τ * ((a x) ^ n) ^ (1 - τ) = (a x) ^ n₀ := by
      rw [← Real.rpow_mul (hpos x).le, ← Real.rpow_mul (hpos x).le,
        ← Real.rpow_add_of_nonneg (hpos x).le (mul_nonneg hm0.le hτ_nn)
          (mul_nonneg (by linarith) h1τ_nn)]
      have hexp : m * τ + n * (1 - τ) = n₀ := by linarith only [hbal]
      rw [hexp]
    rwa [hprod] at hgm
  have him : Integrable (fun x => (a x) ^ m) volume := integrable_of_integral_eq_one hm_int
  have hin : Integrable (fun x => (a x) ^ n) volume := integrable_of_integral_eq_one hn_int
  have hmaj : Integrable (fun x => τ * (a x) ^ m + (1 - τ) * (a x) ^ n) volume :=
    (him.const_mul τ).add (hin.const_mul (1 - τ))
  have hin₀ : Integrable (fun x => (a x) ^ n₀) volume := by
    refine hmaj.mono' (hcont.rpow_const fun x => Or.inl (hpos x).ne').aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos x) n₀)]
    exact hpt x
  refine ⟨hin₀, ?_⟩
  have hle := integral_mono hin₀ hmaj hpt
  rw [integral_add (him.const_mul τ) (hin.const_mul (1 - τ)),
    integral_const_mul, integral_const_mul, hm_int, hn_int] at hle
  linarith only [hle]

private lemma radial_envelope_all_pos {N : ℕ} {s : ℝ} {a : TF049.X N → ℝ}
    (hs : 0 < s) (hpos : ∀ x, 0 < a x) (hmon : ∀ x y : TF049.X N, ‖x‖ ≤ ‖y‖ → a y ≤ a x)
    (hint : Integrable (fun x => (a x) ^ s) volume) (hle1 : (∫ x, (a x) ^ s) ≤ 1)
    {x : TF049.X N} (hx : 0 < ‖x‖) :
    a x ≤ (1 / volume.real (Metric.closedBall (0 : TF049.X N) 1)) ^ (1 / s) *
      ‖x‖ ^ (-(N : ℝ) / s) := by
  let B : ℝ := volume.real (Metric.closedBall (0 : TF049.X N) 1)
  have hB : 0 < B := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hmom : (a x) ^ s * ‖x‖ ^ N ≤ 1 / B := by
    rw [le_div_iff₀ hB, mul_assoc, mul_comm ((a x) ^ s)]
    have hball : ‖x‖ ^ N * B = volume.real (Metric.closedBall (0 : TF049.X N) ‖x‖) := by
      rw [Measure.addHaar_real_closedBall' _ _ (norm_nonneg x), finrank_euclideanSpace_fin]
    rw [hball]
    calc
      volume.real (Metric.closedBall (0 : TF049.X N) ‖x‖) * (a x) ^ s
        = ∫ _y in Metric.closedBall (0 : TF049.X N) ‖x‖, (a x) ^ s := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in Metric.closedBall (0 : TF049.X N) ‖x‖, (a y) ^ s := by
          refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
            hint.integrableOn measurableSet_closedBall fun y hy => ?_
          exact Real.rpow_le_rpow (hpos x).le (hmon y x (mem_closedBall_zero_iff.mp hy)) hs.le
      _ ≤ ∫ y, (a y) ^ s :=
          setIntegral_le_integral hint (.of_forall fun y => (Real.rpow_pos_of_pos (hpos y) s).le)
      _ ≤ 1 := hle1
  have hpx := hpos x
  have ht := Real.rpow_le_rpow (by positivity) hmom (show 0 ≤ 1 / s by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hpx.le,
    mul_one_div_cancel hs.ne', Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    mul_one_div] at ht
  rw [neg_div, Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact ht

private lemma limit_profile_eq_ballTrial {N : ℕ} (hN : 2 ≤ N) {F : ℝ → ℝ}
    (hF_anti : AntitoneOn F (Ioi 0))
    (hF_int2 : Integrable (fun x : TF049.X N => (F ‖x‖) ^ 2) volume)
    (hF_L2 : (∫ x : TF049.X N, (F ‖x‖) ^ 2) = 1)
    (hF_01 : ∀ᵐ x : TF049.X N ∂volume, F ‖x‖ = 0 ∨ F ‖x‖ = 1) :
    (fun x : TF049.X N => F ‖x‖) =ᵐ[volume] ballTrial N := by
  let _ : NeZero N := ⟨by omega⟩
  have hN1 : 1 ≤ N := by omega
  have hne0 : ∀ᵐ x : TF049.X N ∂volume, x ≠ 0 := (volume : Measure (TF049.X N)).ae_ne 0
  let S : Set ℝ := {r : ℝ | 0 < r ∧ (1 / 2 : ℝ) ≤ F r}
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hzero : (fun x : TF049.X N => (F ‖x‖) ^ 2) =ᵐ[volume] 0 := by
      filter_upwards [hne0, hF_01] with x hx0 h01
      have hnotS : ‖x‖ ∉ S := by rw [h_empty]; exact notMem_empty _
      have hlt : F ‖x‖ < 1 / 2 := by
        by_contra hge
        exact hnotS ⟨norm_pos_iff.mpr hx0, not_lt.mp hge⟩
      rcases h01 with h0 | h1
      · simp [h0]
      · linarith
    have hI0 : (∫ x : TF049.X N, (F ‖x‖) ^ 2) = 0 := by
      rw [integral_congr_ae hzero]
      simp
    linarith only [hF_L2, hI0]
  have hS_bdd : BddAbove S := by
    refine ⟨max 1 (4 / unitVolume N), fun r hr => ?_⟩
    rcases le_or_gt r 1 with hr1 | hr1
    · exact hr1.trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      have hvol : (1 / 4 : ℝ) * volume.real (Metric.ball (0 : TF049.X N) r) ≤ 1 := by
        calc
          (1 / 4 : ℝ) * volume.real (Metric.ball (0 : TF049.X N) r)
            = ∫ _x in Metric.ball (0 : TF049.X N) r, (1 / 4 : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in Metric.ball (0 : TF049.X N) r, (F ‖x‖) ^ 2 := by
              refine setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
                hF_int2.integrableOn ?_
              filter_upwards [ae_restrict_of_ae hne0, ae_restrict_mem measurableSet_ball] with x hx0 hx
              have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
              have hxr : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
              have hFx : (1 / 2 : ℝ) ≤ F ‖x‖ := hr.2.trans (hF_anti hxn hr.1 hxr.le)
              nlinarith only [hFx]
          _ ≤ ∫ x : TF049.X N, (F ‖x‖) ^ 2 :=
              setIntegral_le_integral hF_int2 (.of_forall fun _ => sq_nonneg _)
          _ = 1 := hF_L2
      have hball_eq : volume.real (Metric.ball (0 : TF049.X N) r) = r ^ N * unitVolume N := by
        have h := Measure.addHaar_ball_of_pos (volume : Measure (TF049.X N)) (0 : TF049.X N) hr.1
        simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hr.1.le _), unitVolume, lebesgue] using
          congrArg ENNReal.toReal h
      rw [hball_eq] at hvol
      have hr_le_pow : r ≤ r ^ N := by
        calc
          r = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ N := pow_le_pow_right₀ hr1.le hN1
      have huv := unitVolume_pos N
      rw [le_div_iff₀ huv]
      nlinarith only [hvol, hr_le_pow, huv]
  let r₀ : ℝ := sSup S
  have hr₀_pos : 0 < r₀ := by
    obtain ⟨r₁, hr₁⟩ := hS_ne
    exact hr₁.1.trans_le (le_csSup hS_bdd hr₁)
  have hsphere : ∀ᵐ x : TF049.X N ∂volume, ‖x‖ ≠ r₀ := by
    have h0 : volume (Metric.sphere (0 : TF049.X N) r₀) = 0 :=
      Measure.addHaar_sphere (volume : Measure (TF049.X N)) 0 r₀
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
    simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hF_ind : (fun x : TF049.X N => F ‖x‖) =ᵐ[volume]
      (Metric.ball (0 : TF049.X N) r₀).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hne0, hsphere, hF_01] with x hx0 hxr h01
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rcases lt_or_gt_of_ne hxr with hlt | hgt
    · have hmem : x ∈ Metric.ball (0 : TF049.X N) r₀ := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      rw [Set.indicator_of_mem hmem]
      obtain ⟨r', hr'S, hxr'⟩ := exists_lt_of_lt_csSup hS_ne hlt
      have hge : (1 / 2 : ℝ) ≤ F ‖x‖ := hr'S.2.trans (hF_anti hx_pos hr'S.1 hxr'.le)
      rcases h01 with h0 | h1
      · linarith
      · exact h1
    · have hnot : x ∉ Metric.ball (0 : TF049.X N) r₀ := by
        simpa [Metric.mem_ball, dist_zero_right] using not_lt.mpr hgt.le
      rw [Set.indicator_of_notMem hnot]
      have hlt : F ‖x‖ < 1 / 2 := by
        by_contra hge
        have hmemS : ‖x‖ ∈ S := ⟨hx_pos, not_lt.mp hge⟩
        exact hgt.not_ge (le_csSup hS_bdd hmemS)
      rcases h01 with h0 | h1
      · exact h0
      · linarith
  have hr₀_vol : volume.real (Metric.ball (0 : TF049.X N) r₀) = 1 := by
    have hsq : (fun x : TF049.X N => (F ‖x‖) ^ 2) =ᵐ[volume]
        (Metric.ball (0 : TF049.X N) r₀).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hF_ind] with x hx
      rw [hx]
      by_cases hm : x ∈ Metric.ball (0 : TF049.X N) r₀
      · simp [Set.indicator_of_mem hm]
      · simp [Set.indicator_of_notMem hm]
    have hint_eq := integral_congr_ae hsq
    rw [hF_L2, integral_indicator_const (1 : ℝ) measurableSet_ball, smul_eq_mul, mul_one] at hint_eq
    exact hint_eq.symm
  have hr₀_pow : r₀ ^ N * unitVolume N = 1 := by
    have h := Measure.addHaar_ball_of_pos (volume : Measure (TF049.X N)) (0 : TF049.X N) hr₀_pos
    have hball_eq : volume.real (Metric.ball (0 : TF049.X N) r₀) = r₀ ^ N * unitVolume N := by
      simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr₀_pos.le _), unitVolume, lebesgue] using
        congrArg ENNReal.toReal h
    rw [← hball_eq, hr₀_vol]
  have hr₀_eq : r₀ = unitRadius N := by
    have hR_pow : unitRadius N ^ N * unitVolume N = 1 := by
      rw [unitRadius_root hN1, one_div, inv_mul_cancel₀ (unitVolume_pos N).ne']
    have hpow_eq : r₀ ^ N = unitRadius N ^ N :=
      mul_right_cancel₀ (unitVolume_pos N).ne' (hr₀_pow.trans hR_pow.symm)
    exact (pow_left_inj₀ hr₀_pos.le (unitRadius_pos N).le (by omega : N ≠ 0)).mp hpow_eq
  rw [hr₀_eq] at hF_ind
  exact hF_ind

private lemma uniform_rho_ball_L2_tendsto {N : ℕ} {p q₀ : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀)
    {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ TF049.bound N p ∧
      ∀ α q : ℝ, 0 < α → α < d → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
        TF049.actual N α p q u →
        massL2 (TF046Ann.ρ p q u - ballTrial N) < e := by
  by_contra! hbad
  have hb_pos : 0 < TF049.bound N p := TF049.bound_pos hN hp
  choose α q hα_pos hα_lt hq_ge u hu hmass_ge using fun j : ℕ =>
    hbad (min (TF049.bound N p) (1 / ((j : ℝ) + 1))) (by positivity) (min_le_left _ _)
  have hα_bd (j : ℕ) : α j < TF049.bound N p := (hα_lt j).trans_le (min_le_left _ _)
  have hq_strict (j : ℕ) : 2 * p < q j := hq₀.trans_le (hq_ge j)
  have hα_tendsto : Tendsto α atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun j => (hα_pos j).le) (fun j => (hα_lt j).le.trans (min_le_right _ _))
  let a : ℕ → TF049.X N → ℝ := fun j => TF046Ann.ρ p (q j) (u j)
  let m : ℝ := 2 / p
  let n₀ : ℝ := q₀ / p
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm1 : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hn₀_gt2 : 2 < n₀ := (lt_div_iff₀ hp0).mpr hq₀
  have hn₀_pos : 0 < n₀ := by linarith
  have ha_pos (j : ℕ) (x : TF049.X N) : 0 < a j x :=
    TF049.actual_rho_pos hN hp hp2 (hq_strict j) (hu j) x
  have ha_cont (j : ℕ) : Continuous (a j) :=
    TF049.actual_rho_cont hN hp hp2 (hq_strict j) (hu j)
  have ha_mono (j : ℕ) (x y : TF049.X N) (hxy : ‖x‖ ≤ ‖y‖) : a j y ≤ a j x :=
    TF049.actual_rho_mono hN hp hp2 (hq_strict j) (hu j) hxy
  have ha_m (j : ℕ) : (∫ x : TF049.X N, (a j x) ^ m) = 1 :=
    (TF049.actual_scale_length_pos hN hp hp2 (hq_strict j) (hu j)).2.2.1
  have ha_n (j : ℕ) : (∫ x : TF049.X N, (a j x) ^ (q j / p)) = 1 :=
    (TF049.actual_scale_length_pos hN hp hp2 (hq_strict j) (hu j)).2.2.2
  have ha_m_int (j : ℕ) : Integrable (fun x : TF049.X N => (a j x) ^ m) volume :=
    integrable_of_integral_eq_one (ha_m j)
  have ha_n₀ (j : ℕ) : Integrable (fun x : TF049.X N => (a j x) ^ n₀) volume ∧
      (∫ x : TF049.X N, (a j x) ^ n₀) ≤ 1 :=
    interp_moment_le_one hm0 (hm2.trans hn₀_gt2)
      (div_le_div_of_nonneg_right (hq_ge j) hp0.le)
      (ha_cont j) (ha_pos j) (ha_m j) (ha_n j)
  have ha_L2_tendsto : Tendsto (fun j => ∫ x : TF049.X N, (a j x) ^ 2) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨d, hd, _, hL2⟩ := uniform_L2_tendsto hN hp hp2 hq₀ hε
    filter_upwards [Metric.tendsto_nhds.mp hα_tendsto d hd] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (hα_pos j)] at hj
    obtain ⟨hlo, hhi⟩ := hL2 (α j) (q j) (hα_pos j) hj (hq_ge j) (u j) (hu j)
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hhi, hε]⟩
  -- Radial profiles g j r = a j (r • e₀)
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (TF049.X N) zero_le_one
  let g : ℕ → ℝ → ℝ := fun j r => a j (r • e₀)
  have hg_eq (j : ℕ) (x : TF049.X N) : a j x = g j ‖x‖ := by
    have hn : ‖‖x‖ • e₀‖ = ‖x‖ := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    exact le_antisymm (ha_mono j (‖x‖ • e₀) x hn.le) (ha_mono j x (‖x‖ • e₀) hn.ge)
  have hg_anti (j : ℕ) : AntitoneOn (g j) (Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hr
    have h1 : ‖r₁ • e₀‖ = r₁ := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos hr₁]
    have h2 : ‖r₂ • e₀‖ = r₂ := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos hr₂]
    exact ha_mono j (r₁ • e₀) (r₂ • e₀) (by rw [h1, h2]; exact hr)
  have hg_nn (j : ℕ) (r : ℝ) (_ : 0 < r) : 0 ≤ g j r := (ha_pos j _).le
  -- Uniform integrable L2 majorant via TF046M.powCut
  let B : ℝ := volume.real (Metric.closedBall (0 : TF049.X N) 1)
  have hB : 0 < B := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  let Env : ℝ → ℝ := fun r =>
    if r < 1 then (1 / B) ^ (1 / n₀) * r ^ (-(N : ℝ) / n₀)
    else (1 / B) ^ (1 / m) * r ^ (-(N : ℝ) / m)
  have hg_le_Env (j : ℕ) (r : ℝ) (hr : 0 < r) : g j r ≤ Env r := by
    have hnorm : ‖r • e₀‖ = r := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    dsimp only [Env]
    split
    · have h := radial_envelope_all_pos hn₀_pos (ha_pos j) (ha_mono j) (ha_n₀ j).1 (ha_n₀ j).2
        (x := r • e₀) (hnorm.symm ▸ hr)
      rwa [hnorm] at h
    · have h := radial_envelope_all_pos hm0 (ha_pos j) (ha_mono j) (ha_m_int j) (ha_m j).le
        (x := r • e₀) (hnorm.symm ▸ hr)
      rwa [hnorm] at h
  let t₁ : ℝ := (N : ℝ) * (1 - 2 / n₀)
  let d₁ : ℝ := (N : ℝ) * (2 / m - 1)
  have ht₁ : 0 < t₁ := by
    unfold t₁
    have h1 : 2 / n₀ < 1 := (div_lt_one hn₀_pos).mpr hn₀_gt2
    exact mul_pos hNpos (sub_pos.mpr h1)
  have hd₁ : 0 < d₁ := by
    unfold d₁
    have h1 : 1 < 2 / m := (one_lt_div hm0).mpr hm2
    exact mul_pos hNpos (sub_pos.mpr h1)
  let dom : TF049.X N → ℝ := fun x =>
    (1 / B) ^ (2 / n₀) * TF046M.powCut N t₁ (Iio 1) x +
    (1 / B) ^ (2 / m) * TF046M.powCut N (0 - d₁) (Ici 1) x
  have hdom_int : Integrable dom volume :=
    ((powCut_near_integrable hN ht₁).const_mul _).add
      ((powCut_far_integrable hN hd₁).const_mul _)
  have ha_sq_le_dom (j : ℕ) {x : TF049.X N} (hx : x ≠ 0) : (a j x) ^ 2 ≤ dom x := by
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hle : a j x ≤ Env ‖x‖ := (hg_eq j x).symm ▸ hg_le_Env j ‖x‖ hxp
    have hsq : (a j x) ^ 2 ≤ (Env ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (ha_pos j x).le hle 2
    apply hsq.trans
    dsimp only [Env, dom]
    by_cases hx1 : ‖x‖ < 1
    · simp only [hx1, ite_true]
      have hcut1 : TF046M.powCut N t₁ (Iio 1) x = ‖x‖ ^ (t₁ - (N : ℝ)) := by
        unfold TF046M.powCut
        simp [hx, Set.indicator_of_mem (show ‖x‖ ∈ Iio (1 : ℝ) from hx1)]
      have hcut2 : TF046M.powCut N (0 - d₁) (Ici 1) x = 0 := by
        unfold TF046M.powCut
        simp [hx, Set.indicator_of_notMem (show ‖x‖ ∉ Ici (1 : ℝ) from not_le.mpr hx1)]
      rw [hcut1, hcut2, mul_zero, add_zero, mul_pow,
        ← Real.rpow_natCast ((1 / B) ^ (1 / n₀)) 2, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (‖x‖ ^ (-(N : ℝ) / n₀)) 2, ← Real.rpow_mul hxp.le]
      have he1 : 1 / n₀ * (2 : ℕ) = 2 / n₀ := by push_cast; ring
      have he2 : -(N : ℝ) / n₀ * (2 : ℕ) = t₁ - (N : ℝ) := by
        unfold t₁; push_cast; field_simp [hn₀_pos.ne']; ring
      rw [he1, he2]
    · simp only [hx1, ite_false]
      have hge1 : 1 ≤ ‖x‖ := le_of_not_gt hx1
      have hcut1 : TF046M.powCut N t₁ (Iio 1) x = 0 := by
        unfold TF046M.powCut
        simp [hx, Set.indicator_of_notMem (show ‖x‖ ∉ Iio (1 : ℝ) from hx1)]
      have hcut2 : TF046M.powCut N (0 - d₁) (Ici 1) x = ‖x‖ ^ (0 - d₁ - (N : ℝ)) := by
        unfold TF046M.powCut
        simp [hx, Set.indicator_of_mem (show ‖x‖ ∈ Ici (1 : ℝ) from hge1)]
      rw [hcut1, hcut2, mul_zero, zero_add, mul_pow,
        ← Real.rpow_natCast ((1 / B) ^ (1 / m)) 2, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (‖x‖ ^ (-(N : ℝ) / m)) 2, ← Real.rpow_mul hxp.le]
      have he1 : 1 / m * (2 : ℕ) = 2 / m := by push_cast; ring
      have he2 : -(N : ℝ) / m * (2 : ℕ) = 0 - d₁ - (N : ℝ) := by
        unfold d₁; push_cast; field_simp [hm0.ne']; ring
      rw [he1, he2]
  -- Helly subsequence extraction
  obtain ⟨σ, hσ, F, hF_anti, hF_nn, hD_count, hF_conv⟩ :=
    TF153Prior.TfcTf000.Window32Profile.positive_radius_helly_subsequence
      hg_anti hg_nn (fun r hr => ⟨Env r, fun j => hg_le_Env j r hr⟩)
  -- Almost-everywhere convergence a (σ k) x → F ‖x‖
  let D : Set ℝ := {r : ℝ | 0 < r ∧ ¬ ContinuousWithinAt F (Ioi 0) r}
  have hD_null : volume {x : TF049.X N | ‖x‖ ∈ D} = 0 := by
    have hunion : {x : TF049.X N | ‖x‖ ∈ D} = ⋃ r ∈ D, Metric.sphere (0 : TF049.X N) r := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, Metric.mem_sphere, dist_zero_right, exists_prop]
      exact ⟨fun h => ⟨‖x‖, h, rfl⟩, fun ⟨r, hr, hrx⟩ => hrx ▸ hr⟩
    rw [hunion]
    exact (measure_biUnion_null_iff hD_count).mpr fun r _ =>
      Measure.addHaar_sphere (volume : Measure (TF049.X N)) 0 r
  have hne0 : ∀ᵐ x : TF049.X N ∂volume, x ≠ 0 := (volume : Measure (TF049.X N)).ae_ne 0
  have hae_conv : ∀ᵐ x : TF049.X N ∂volume,
      Tendsto (fun k => a (σ k) x) atTop (𝓝 (F ‖x‖)) := by
    filter_upwards [hne0, measure_eq_zero_iff_ae_notMem.mp hD_null] with x hx0 hxD
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hcontF : ContinuousWithinAt F (Ioi 0) ‖x‖ := by
      by_contra hnc
      exact hxD ⟨hxp, hnc⟩
    have hlim := hF_conv ‖x‖ hxp hcontF
    simpa only [hg_eq] using hlim
  have hF_meas : AEStronglyMeasurable (fun x : TF049.X N => F ‖x‖) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => (ha_cont (σ k)).aestronglyMeasurable) hae_conv
  have hF_sq_le_dom : ∀ᵐ x : TF049.X N ∂volume, (F ‖x‖) ^ 2 ≤ dom x := by
    filter_upwards [hne0, hae_conv] with x hx0 hconv
    exact le_of_tendsto (hconv.pow 2) (.of_forall fun k => ha_sq_le_dom (σ k) hx0)
  have hF_nn_ae : ∀ᵐ x : TF049.X N ∂volume, 0 ≤ F ‖x‖ := by
    filter_upwards [hne0] with x hx0
    exact hF_nn ‖x‖ (norm_pos_iff.mpr hx0)
  have hF_int2 : Integrable (fun x : TF049.X N => (F ‖x‖) ^ 2) volume := by
    refine hdom_int.mono' (hF_meas.pow 2) ?_
    filter_upwards [hF_sq_le_dom] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  -- Dominated convergence for L2 norm and L2 difference
  have hL2_F_eq : (∫ x : TF049.X N, (F ‖x‖) ^ 2) = 1 := by
    have hdct : Tendsto (fun k => ∫ x : TF049.X N, (a (σ k) x) ^ 2) atTop
        (𝓝 (∫ x : TF049.X N, (F ‖x‖) ^ 2)) := by
      refine tendsto_integral_of_dominated_convergence dom
        (fun k => ((ha_cont (σ k)).pow 2).aestronglyMeasurable) hdom_int
        (fun k => ?_) ?_
      · filter_upwards [hne0] with x hx0
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact ha_sq_le_dom (σ k) hx0
      · filter_upwards [hae_conv] with x hconv
        exact hconv.pow 2
    exact tendsto_nhds_unique hdct (ha_L2_tendsto.comp hσ.tendsto_atTop)
  have hdiff_F_tendsto : Tendsto (fun k => ∫ x : TF049.X N, (a (σ k) x - F ‖x‖) ^ 2)
      atTop (𝓝 0) := by
    have hdct : Tendsto (fun k => ∫ x : TF049.X N, (a (σ k) x - F ‖x‖) ^ 2) atTop
        (𝓝 (∫ _x : TF049.X N, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 2 * dom x)
        (fun k => ((ha_cont (σ k)).aestronglyMeasurable.sub hF_meas).pow 2)
        (hdom_int.const_mul 2) (fun k => ?_) ?_
      · filter_upwards [hne0, hF_sq_le_dom, hF_nn_ae] with x hx0 hFdom hFnn
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := ha_sq_le_dom (σ k) hx0
        have h2 : 0 ≤ a (σ k) x * F ‖x‖ := mul_nonneg (ha_pos (σ k) x).le hFnn
        nlinarith only [h1, hFdom, h2]
      · filter_upwards [hae_conv] with x hconv
        have hsub : Tendsto (fun k => a (σ k) x - F ‖x‖) atTop (𝓝 0) := by
          simpa only [sub_self] using hconv.sub (tendsto_const_nhds (x := F ‖x‖))
        simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hsub.pow 2
    simpa only [integral_zero] using hdct
  -- Fatou for m and n₀ moments of F
  have hFatou : ∀ {s : ℝ}, 0 < s →
      (∀ k, Integrable (fun x : TF049.X N => (a (σ k) x) ^ s) volume ∧
        (∫ x : TF049.X N, (a (σ k) x) ^ s) ≤ 1) →
      Integrable (fun x : TF049.X N => (F ‖x‖) ^ s) volume ∧
        (∫ x : TF049.X N, (F ‖x‖) ^ s) ≤ 1 := by
    intro s hs hseq
    let fk : ℕ → TF049.X N → ℝ≥0∞ := fun k x => ENNReal.ofReal ((a (σ k) x) ^ s)
    have hfk_meas (k : ℕ) : Measurable (fk k) :=
      ((ha_cont (σ k)).measurable.pow_const s).ennreal_ofReal
    have hfk_int (k : ℕ) : (∫⁻ x : TF049.X N, fk k x) ≤ 1 := by
      have heq := ofReal_integral_eq_lintegral_ofReal (hseq k).1
        (.of_forall fun x => (Real.rpow_pos_of_pos (ha_pos (σ k) x) s).le)
      rw [← heq]
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hseq k).2
    have hliminf_eq : ∀ᵐ x : TF049.X N ∂volume,
        ENNReal.ofReal ((F ‖x‖) ^ s) = liminf (fun k => fk k x) atTop := by
      filter_upwards [hae_conv] with x hconv
      have hpow : Tendsto (fun k => (a (σ k) x) ^ s) atTop (𝓝 ((F ‖x‖) ^ s)) :=
        (Real.continuousAt_rpow_const (F ‖x‖) s (Or.inr hs.le)).tendsto.comp hconv
      exact (ENNReal.continuous_ofReal.tendsto _ |>.comp hpow).liminf_eq.symm
    have hlint_le : (∫⁻ x : TF049.X N, ENNReal.ofReal ((F ‖x‖) ^ s)) ≤ 1 := by
      calc
        (∫⁻ x : TF049.X N, ENNReal.ofReal ((F ‖x‖) ^ s))
          = ∫⁻ x : TF049.X N, liminf (fun k => fk k x) atTop := lintegral_congr_ae hliminf_eq
        _ ≤ liminf (fun k => ∫⁻ x : TF049.X N, fk k x) atTop :=
            lintegral_liminf_le hfk_meas
        _ ≤ 1 := liminf_le_of_frequently_le' (Eventually.of_forall hfk_int).frequently
    have hFs_meas : AEStronglyMeasurable (fun x : TF049.X N => (F ‖x‖) ^ s) volume :=
      (Real.continuous_rpow_const hs.le).comp_aestronglyMeasurable hF_meas
    have hFs_int : Integrable (fun x : TF049.X N => (F ‖x‖) ^ s) volume := by
      refine ⟨hFs_meas, ?_⟩
      unfold HasFiniteIntegral
      have hnorm : (fun x : TF049.X N => ‖(F ‖x‖) ^ s‖ₑ) =ᵐ[volume]
          (fun x : TF049.X N => ENNReal.ofReal ((F ‖x‖) ^ s)) := by
        filter_upwards [hF_nn_ae] with x hx
        exact Real.eNorm_eq_ofReal (Real.rpow_nonneg hx s)
      rw [lintegral_congr_ae hnorm]
      exact hlint_le.trans_lt ENNReal.one_lt_top
    refine ⟨hFs_int, ?_⟩
    have hreal : ENNReal.ofReal (∫ x : TF049.X N, (F ‖x‖) ^ s) ≤ ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hFs_int
        (hF_nn_ae.mono fun x hx => Real.rpow_nonneg hx s), ENNReal.ofReal_one]
      exact hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hreal
  obtain ⟨hFm_int, hFm_le⟩ := hFatou hm0 fun k => ⟨ha_m_int (σ k), (ha_m (σ k)).le⟩
  obtain ⟨hFn₀_int, hFn₀_le⟩ := hFatou hn₀_pos fun k => ha_n₀ (σ k)
  -- Force F ‖x‖ ∈ {0, 1} a.e. via strict Young
  let τ : ℝ := (n₀ - 2) / (n₀ - m)
  have hnm : 0 < n₀ - m := by linarith
  have hτ_nn : 0 ≤ τ := div_nonneg (by linarith) hnm.le
  have h1τ_nn : 0 ≤ 1 - τ := by
    unfold τ
    rw [sub_nonneg, div_le_one hnm]
    linarith
  let Δ : TF049.X N → ℝ := fun x =>
    τ * (F ‖x‖) ^ m + (1 - τ) * (F ‖x‖) ^ n₀ - (F ‖x‖) ^ 2
  have hΔ_int : Integrable Δ volume :=
    ((hFm_int.const_mul τ).add (hFn₀_int.const_mul (1 - τ))).sub hF_int2
  have hΔ_nn : 0 ≤ᵐ[volume] Δ := by
    filter_upwards [hF_nn_ae] with x hx
    exact sub_nonneg.mpr (strict_young_two hm1 hm2 hn₀_gt2 hx).1
  have hΔ_int_zero : (∫ x : TF049.X N, Δ x) = 0 := by
    have hge0 : 0 ≤ ∫ x : TF049.X N, Δ x := integral_nonneg_of_ae hΔ_nn
    have hle0 : (∫ x : TF049.X N, Δ x) ≤ 0 := by
      dsimp only [Δ]
      have hsum_int : Integrable (fun x : TF049.X N => τ * (F ‖x‖) ^ m + (1 - τ) * (F ‖x‖) ^ n₀) volume :=
        (hFm_int.const_mul τ).add (hFn₀_int.const_mul (1 - τ))
      rw [integral_sub hsum_int hF_int2,
        integral_add (hFm_int.const_mul τ) (hFn₀_int.const_mul (1 - τ)),
        integral_const_mul, integral_const_mul, hL2_F_eq]
      have h1 : τ * (∫ x : TF049.X N, (F ‖x‖) ^ m) ≤ τ * 1 := mul_le_mul_of_nonneg_left hFm_le hτ_nn
      have h2 : (1 - τ) * (∫ x : TF049.X N, (F ‖x‖) ^ n₀) ≤ (1 - τ) * 1 :=
        mul_le_mul_of_nonneg_left hFn₀_le h1τ_nn
      linarith only [h1, h2]
    exact le_antisymm hle0 hge0
  have hΔ_ae0 : Δ =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hΔ_nn hΔ_int).mp hΔ_int_zero
  have hF_01 : ∀ᵐ x : TF049.X N ∂volume, F ‖x‖ = 0 ∨ F ‖x‖ = 1 := by
    filter_upwards [hF_nn_ae, hΔ_ae0] with x hx hΔx
    exact (strict_young_two hm1 hm2 hn₀_gt2 hx).2 (sub_eq_zero.mp hΔx)
  -- Identify F ‖·‖ =ᵐ ballTrial N and derive contradiction
  have hF_ball : (fun x : TF049.X N => F ‖x‖) =ᵐ[volume] ballTrial N :=
    limit_profile_eq_ballTrial hN hF_anti hF_int2 hL2_F_eq hF_01
  have hmass_tendsto : Tendsto (fun k => massL2 (a (σ k) - ballTrial N)) atTop (𝓝 0) := by
    apply hdiff_F_tendsto.congr'
    refine .of_forall fun k => ?_
    unfold massL2 lebesgue
    apply integral_congr_ae
    filter_upwards [hF_ball] with x hx
    simp only [Pi.sub_apply, sq_abs, hx]
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hmass_tendsto e he).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (massL2_nonneg _)] at hk
  exact (hmass_ge (σ k)).not_gt hk

/-! ### Part 4: Uniform bulk/exterior pointwise convergence and bulk g -> 1 -/

private lemma annulus_point_of_massL2_lt {N : ℕ}
    {f : TF049.X N → ℝ} (hf : MemLp f 2 volume)
    {a b e : ℝ} (he : 0 < e)
    (hsmall : massL2 (f - ballTrial N) <
      volume.real {x : TF049.X N | a < ‖x‖ ∧ ‖x‖ < b} * e ^ 2) :
    ∃ x : TF049.X N, a < ‖x‖ ∧ ‖x‖ < b ∧ |f x - ballTrial N x| < e := by
  let s : Set (TF049.X N) := {x : TF049.X N | a < ‖x‖ ∧ ‖x‖ < b}
  have hs : IsOpen s :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hfin : volume s ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (show s ⊆ Metric.ball (0 : TF049.X N) b from
      fun y hy => by simpa only [Metric.mem_ball, dist_zero_right] using hy.2)) measure_ball_lt_top)
  by_contra! hbad
  have hInt : Integrable (fun x : TF049.X N => |f x - ballTrial N x| ^ 2) volume := by
    simp only [sq_abs]
    exact (hf.sub (ballIndicator_memLp N 2 (unitRadius N))).integrable_sq
  have hbound : (∫ x : TF049.X N, s.indicator (fun _ => e ^ 2) x) ≤ massL2 (f - ballTrial N) := by
    refine integral_mono ((integrableOn_const hfin).integrable_indicator hs.measurableSet) hInt
      fun y => ?_
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy]
      exact pow_le_pow_left₀ he.le (hbad y hy.1 hy.2) 2
    · rw [Set.indicator_of_notMem hy]
      exact sq_nonneg _
  rw [integral_indicator_const _ hs.measurableSet, smul_eq_mul] at hbound
  exact hsmall.not_ge hbound

private lemma annulus_volume_pos {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < volume.real {x : TF049.X N | a < ‖x‖ ∧ ‖x‖ < b} := by
  let s : Set (TF049.X N) := {x : TF049.X N | a < ‖x‖ ∧ ‖x‖ < b}
  have hs : IsOpen s :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨x, hx⟩ := exists_norm_eq (TF049.X N) (show 0 ≤ (a + b) / 2 by linarith)
  have hne : s.Nonempty := ⟨x, by change a < ‖x‖ ∧ ‖x‖ < b; constructor <;> linarith⟩
  have hfin : volume s ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (show s ⊆ Metric.ball (0 : TF049.X N) b from
      fun y hy => by simpa only [Metric.mem_ball, dist_zero_right] using hy.2)) measure_ball_lt_top)
  exact ENNReal.toReal_pos (hs.measure_pos volume hne).ne' hfin

private lemma uniform_rho_annuli {N : ℕ} {p q₀ δ e : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀)
    (hδ : 0 < δ) (hδR : δ < TF046Ann.R N / 4) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ TF049.bound N p ∧
      ∀ α q : ℝ, 0 < α → α < d → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
        TF049.actual N α p q u →
        (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - δ → |TF046Ann.ρ p q u x - 1| < e) ∧
        (∀ x : TF049.X N, TF046Ann.R N + δ ≤ ‖x‖ → |TF046Ann.ρ p q u x| < e) := by
  have hR : 0 < TF046Ann.R N := TF049.R_pos N
  have hvin : 0 < volume.real {x : TF049.X N | TF046Ann.R N - δ < ‖x‖ ∧ ‖x‖ < TF046Ann.R N} :=
    annulus_volume_pos hN (by linarith) (by linarith)
  have hvout : 0 < volume.real {x : TF049.X N | TF046Ann.R N < ‖x‖ ∧ ‖x‖ < TF046Ann.R N + δ} :=
    annulus_volume_pos hN hR.le (by linarith)
  let η : ℝ := min (volume.real {x : TF049.X N | TF046Ann.R N - δ < ‖x‖ ∧ ‖x‖ < TF046Ann.R N} * e ^ 2)
    (volume.real {x : TF049.X N | TF046Ann.R N < ‖x‖ ∧ ‖x‖ < TF046Ann.R N + δ} * e ^ 2)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨d₁, hd₁, hd₁b, hL2⟩ := uniform_rho_ball_L2_tendsto hN hp hp2 hq₀ hη
  obtain ⟨d₂, hd₂, _, hpk⟩ := uniform_peak_tendsto hN hp hp2 hq₀ he
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, (min_le_left _ _).trans hd₁b, ?_⟩
  intro α q hα hαd hq_ge u hu
  have hq : 2 * p < q := hq₀.trans_le hq_ge
  have hα₁ : α < d₁ := hαd.trans_le (min_le_left _ _)
  have hα₂ : α < d₂ := hαd.trans_le (min_le_right _ _)
  have hαb : α < TF049.bound N p := hα₁.trans_le hd₁b
  have hmem := actual_rho_memLp_two hN hp hp2 hq hα hαb hu
  have hm := hL2 α q hα hα₁ hq_ge u hu
  have hpeak := hpk α q hα hα₂ hq_ge u hu
  obtain ⟨y_in, hy_in1, hy_in2, hdist_in⟩ := annulus_point_of_massL2_lt hmem
    he (hm.trans_le (min_le_left _ _))
  obtain ⟨y_out, hy_out1, hy_out2, hdist_out⟩ := annulus_point_of_massL2_lt hmem
    he (hm.trans_le (min_le_right _ _))
  have hbt_in : ballTrial N y_in = 1 := by
    have hmem_ball : y_in ∈ Metric.ball (0 : TF049.X N) (unitRadius N) := by
      simpa only [Metric.mem_ball, dist_zero_right, TF046Ann.radius_eq] using hy_in2
    simp [ballTrial, TfcTf000.ballIndicator, Set.indicator_of_mem hmem_ball]
  have hbt_out : ballTrial N y_out = 0 := by
    have hnot_ball : y_out ∉ Metric.ball (0 : TF049.X N) (unitRadius N) := by
      simpa only [Metric.mem_ball, dist_zero_right, TF046Ann.radius_eq] using not_lt.mpr hy_out1.le
    simp [ballTrial, TfcTf000.ballIndicator, Set.indicator_of_notMem hnot_ball]
  rw [hbt_in] at hdist_in
  rw [hbt_out, sub_zero] at hdist_out
  constructor
  · intro x hx
    have hlo : TF046Ann.ρ p q u y_in ≤ TF046Ann.ρ p q u x :=
      TF049.actual_rho_mono hN hp hp2 hq hu (hx.trans hy_in1.le)
    have hhi : TF046Ann.ρ p q u x ≤ TF046Ann.ρ p q u 0 :=
      TF049.actual_rho_mono hN hp hp2 hq hu (by simp)
    exact abs_lt.mpr ⟨by linarith only [hlo, (abs_lt.mp hdist_in).1],
      by linarith only [hhi, (abs_lt.mp hpeak).2]⟩
  · intro x hx
    have hpos_x : 0 < TF046Ann.ρ p q u x := TF049.actual_rho_pos hN hp hp2 hq hu x
    have hhi : TF046Ann.ρ p q u x ≤ TF046Ann.ρ p q u y_out :=
      TF049.actual_rho_mono hN hp hp2 hq hu (hy_out2.le.trans hx)
    rw [abs_of_pos hpos_x]
    exact lt_of_le_of_lt hhi (lt_of_le_of_lt (le_abs_self _) hdist_out)

private lemma uniform_bulk_g_tendsto {N : ℕ} {p q₀ δ e : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀)
    (hδ : 0 < δ) (hδR : δ < TF046Ann.R N / 4) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ TF049.bound N p ∧
      ∀ α q : ℝ, 0 < α → α < d → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
        TF049.actual N α p q u →
        ∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - δ →
          |TF046Ann.θ N p q α * (TF046Ann.ρ p q u x) ^ (2 / p - 1) +
            (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u x) ^ (q / p - 1) - 1| < e := by
  have hN1 : 1 ≤ N := by omega
  let η : ℝ := min (e / 4) (1 / 4)
  have hη : 0 < η := by unfold η; positivity
  let e₂ : ℝ := η / 2
  have he₂ : 0 < e₂ := half_pos hη
  have he₂_lt1 : e₂ < 1 := by
    have : η ≤ 1 / 4 := min_le_right _ _
    unfold e₂; linarith
  obtain ⟨C_far, hC_far, hpot_up⟩ := uniform_pot_upper hN hp hp2 hq₀
  obtain ⟨d_C, hd_C, _, hC_near⟩ := uniform_Cval_tendsto hN hp hp2 hq₀ hη
  obtain ⟨d_H, hd_H, _, hH_near⟩ := uniform_peak_tendsto hN hp hp2 hq₀ (e := η / 4) (by positivity)
  obtain ⟨d_ann, hd_ann, _, hann_half⟩ := uniform_rho_annuli hN hp hp2 hq₀
    (δ := δ / 2) (half_pos hδ) (by linarith) he₂
  -- Upper envelope: mass N α * (1 + η / 4) + C_far * α → 1 + η / 4 < 1 + η
  have hup_tend : Tendsto (fun α : ℝ => TF046M.mass N α * (1 + η / 4) + C_far * α)
      (𝓝[>] 0) (𝓝 (1 + η / 4)) := by
    have hm : Tendsto (fun α : ℝ => TF046M.mass N α * (1 + η / 4))
        (𝓝[>] 0) (𝓝 (1 * (1 + η / 4))) :=
      ((TF046M.mass_at_zero hN).mono_left nhdsWithin_le_nhds).mul_const (1 + η / 4)
    have hf : Tendsto (fun α : ℝ => C_far * α) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul C_far
    simpa only [one_mul, add_zero] using hm.add hf
  obtain ⟨d_up, hd_up, hup_near⟩ := eventually_Ioo_of_tendsto_nhdsWithin_Ioi hup_tend
    (show 0 < η / 2 by positivity)
  -- Lower envelope: (1 - e₂) * cutoffKernel integral → 1 - η / 2 > 1 - η
  have hlo_tend : Tendsto (fun α : ℝ =>
      (1 - e₂) * (∫ z : TF049.X N, cutoffKernel N α (δ / 2) z ∂lebesgue N))
      (𝓝[>] 0) (𝓝 (1 - e₂)) := by
    simpa only [mul_one] using (cutoffKernel_integral_tendsto hN1 (half_pos hδ)).const_mul (1 - e₂)
  obtain ⟨d_lo, hd_lo, hlo_near⟩ := eventually_Ioo_of_tendsto_nhdsWithin_Ioi hlo_tend
    (show 0 < η / 2 by positivity)
  have hb_pos : 0 < TF049.bound N p := TF049.bound_pos hN hp
  let d : ℝ := min (TF049.bound N p / 2)
    (min d_C (min d_H (min d_ann (min d_up d_lo))))
  refine ⟨d, by unfold d; positivity, (min_le_left _ _).trans (by linarith), ?_⟩
  intro α q hα hαd hq_ge u hu x hx
  have hq : 2 * p < q := hq₀.trans_le hq_ge
  have hα_half : α ≤ TF049.bound N p / 2 := (hαd.trans_le (min_le_left _ _)).le
  have hαb : α < TF049.bound N p := hα_half.trans_lt (half_lt_self hb_pos)
  have hαN : α < (N : ℝ) := hαb.trans_le TF049.bound_le_N
  have h1 := hαd.trans_le (min_le_right _ _)
  have hαC : α < d_C := h1.trans_le (min_le_left _ _)
  have h2 := h1.trans_le (min_le_right _ _)
  have hαH : α < d_H := h2.trans_le (min_le_left _ _)
  have h3 := h2.trans_le (min_le_right _ _)
  have hαann : α < d_ann := h3.trans_le (min_le_left _ _)
  have h4 := h3.trans_le (min_le_right _ _)
  have hαup : α < d_up := h4.trans_le (min_le_left _ _)
  have hαlo : α < d_lo := h4.trans_le (min_le_right _ _)
  -- Upper bound on pot u x
  have hpot_lt : TF049.pot N α p q u x < 1 + η := by
    have hm_nn : 0 ≤ TF046M.mass N α := by
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      unfold TF046M.mass
      have h1' := Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) - α) / 2 by linarith)
      have h2' := Real.Gamma_pos_of_pos (show 0 < (N : ℝ) / 2 by positivity)
      have h3' := Real.Gamma_pos_of_pos (show 0 < α / 2 + 1 by positivity)
      positivity
    have hH_le : TF046Ann.ρ p q u 0 ≤ 1 + η / 4 :=
      by linarith only [(abs_lt.mp (hH_near α q hα hαH hq_ge u hu)).2]
    have hpot0 := hpot_up α q hα hα_half hq_ge u hu x
    have hmul : TF046M.mass N α * TF046Ann.ρ p q u 0 ≤ TF046M.mass N α * (1 + η / 4) :=
      mul_le_mul_of_nonneg_left hH_le hm_nn
    have hup_e := (abs_lt.mp (hup_near α hα hαup)).2
    linarith only [hpot0, hmul, hup_e, hη]
  -- Lower bound on pot u x
  have hpot_gt : 1 - η < TF049.pot N α p q u x := by
    have hpot_int := actual_pot_integrable hN hp hp2 hq hα hαb hu x
    have hck : Integrable (cutoffKernel N α (δ / 2)) volume :=
      cutoffKernel_integrable hN1 hα hαN
    have hcut_int : Integrable (fun y : TF049.X N =>
        (1 - e₂) * cutoffKernel N α (δ / 2) (x - y)) volume :=
      (hck.comp_sub_left x).const_mul (1 - e₂)
    have hbulk := (hann_half α q hα hαann hq_ge u hu).1
    have hmono_int : (∫ y : TF049.X N, (1 - e₂) * cutoffKernel N α (δ / 2) (x - y)) ≤
        TF049.pot N α p q u x := by
      refine integral_mono hcut_int hpot_int fun y => ?_
      by_cases hy : x - y ∈ Metric.ball (0 : TF049.X N) (δ / 2)
      · have hxy : ‖x - y‖ < δ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have hyn : ‖y‖ ≤ TF046Ann.R N - δ / 2 := by
          have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
            have := norm_sub_le x (x - y)
            simpa [sub_sub_cancel] using this
          linarith only [htri, hx, hxy]
        have hρ_gt : 1 - e₂ < TF046Ann.ρ p q u y := by
          have := (abs_lt.mp (hbulk y hyn)).1
          linarith only [this]
        have hK_nn : 0 ≤ TF049.K N α (x - y) := TF046S.riesz_pos hα hαN (x - y)
        change (1 - e₂) * (Metric.ball (0 : Space N) (δ / 2)).indicator (rieszKernel N α) (x - y) ≤ _
        rw [Set.indicator_of_mem hy, mul_comm]
        exact mul_le_mul_of_nonneg_left hρ_gt.le hK_nn
      · change (1 - e₂) * (Metric.ball (0 : Space N) (δ / 2)).indicator (rieszKernel N α) (x - y) ≤ _
        rw [Set.indicator_of_notMem hy, mul_zero]
        exact mul_nonneg (TF046S.riesz_pos hα hαN (x - y))
          (TF049.actual_rho_pos hN hp hp2 hq hu y).le
    have hlhs_eq : (∫ y : TF049.X N, (1 - e₂) * cutoffKernel N α (δ / 2) (x - y)) =
        (1 - e₂) * (∫ z : TF049.X N, cutoffKernel N α (δ / 2) z ∂lebesgue N) := by
      rw [integral_const_mul, integral_sub_left_eq_self (cutoffKernel N α (δ / 2)) volume x]
      rfl
    rw [hlhs_eq] at hmono_int
    have hlo_e := (abs_lt.mp (hlo_near α hα hαlo)).1
    have he₂_def : e₂ = η / 2 := rfl
    linarith only [hmono_int, hlo_e, he₂_def]
  -- Combine pot bounds with Cval bounds via Euler equation
  have hC_e := hC_near α q hα hαC hq_ge u hu
  have hC_gt_half : (1 / 2 : ℝ) < TF049.Cval N α p q u := by
    have h1' := (abs_lt.mp hC_e).1
    have hη_le : η ≤ 1 / 4 := min_le_right _ _
    linarith only [h1', hη_le]
  let g_val : ℝ := TF046Ann.θ N p q α * (TF046Ann.ρ p q u x) ^ (2 / p - 1) +
    (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u x) ^ (q / p - 1)
  have heuler : TF049.pot N α p q u x = TF049.Cval N α p q u * g_val :=
    TF049.actual_pot_euler hN hp hp2 hq hα hαb hu x
  have hdiff : TF049.Cval N α p q u * (g_val - 1) =
      TF049.pot N α p q u x - TF049.Cval N α p q u := by
    rw [heuler]; ring
  have hpot_abs : |TF049.pot N α p q u x - 1| < η :=
    abs_lt.mpr ⟨by linarith only [hpot_gt], by linarith only [hpot_lt]⟩
  have hsub_abs : |TF049.pot N α p q u x - TF049.Cval N α p q u| < 2 * η := by
    have htri : |TF049.pot N α p q u x - TF049.Cval N α p q u| ≤
        |TF049.pot N α p q u x - 1| + |TF049.Cval N α p q u - 1| := by
      have : TF049.pot N α p q u x - TF049.Cval N α p q u =
          (TF049.pot N α p q u x - 1) - (TF049.Cval N α p q u - 1) := by ring
      rw [this]
      exact abs_sub _ _
    linarith only [htri, hpot_abs, hC_e]
  have hprod_abs : TF049.Cval N α p q u * |g_val - 1| < 2 * η := by
    have hC_pos : 0 < TF049.Cval N α p q u := by linarith only [hC_gt_half]
    rw [← abs_of_pos hC_pos, ← abs_mul, hdiff]
    exact hsub_abs
  have hη_e : 4 * η ≤ e := by
    have : η ≤ e / 4 := min_le_left _ _
    linarith only [this]
  have hgn : 0 ≤ |g_val - 1| := abs_nonneg _
  nlinarith only [hC_gt_half, hprod_abs, hη_e, hgn]

/-! ### Main Theorem -/

theorem uniform_high_q_capture {N : ℕ} {p q₀ : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀) :
    (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ d ≤ TF049.bound N p ∧
      ∀ α q : ℝ, 0 < α → α < d → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
        TF049.actual N α p q u →
        |TF049.Cval N α p q u - 1| < e ∧ |TF046Ann.ρ p q u 0 - 1| < e) ∧
    (∃ d_g K_g : ℝ, 0 < d_g ∧ d_g ≤ TF049.bound N p ∧ 0 < K_g ∧
      ∀ α q : ℝ, 0 < α → α < d_g → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
        TF049.actual N α p q u →
        TF046Ann.θ N p q α * (TF046Ann.ρ p q u 0) ^ (2 / p - 1) +
          (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u 0) ^ (q / p - 1) ≤ K_g) ∧
    (∀ δ : ℝ, 0 < δ → δ < TF046Ann.R N / 4 → ∀ e : ℝ, 0 < e →
      ∃ d : ℝ, 0 < d ∧ d ≤ TF049.bound N p ∧
        ∀ α q : ℝ, 0 < α → α < d → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
          TF049.actual N α p q u →
          (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - δ →
            |TF046Ann.ρ p q u x - 1| < e ∧
            |TF046Ann.θ N p q α * (TF046Ann.ρ p q u x) ^ (2 / p - 1) +
              (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u x) ^ (q / p - 1) - 1| < e) ∧
          (∀ x : TF049.X N, TF046Ann.R N + δ ≤ ‖x‖ → |TF046Ann.ρ p q u x| < e)) := by
  refine ⟨?_, uniform_peak_g_bound hN hp hp2 hq₀, ?_⟩
  · intro e he
    obtain ⟨d₁, hd₁, hd₁b, hC⟩ := uniform_Cval_tendsto hN hp hp2 hq₀ he
    obtain ⟨d₂, hd₂, _, hH⟩ := uniform_peak_tendsto hN hp hp2 hq₀ he
    refine ⟨min d₁ d₂, lt_min hd₁ hd₂, (min_le_left _ _).trans hd₁b,
      fun α q hα hαd hq_ge u hu => ?_⟩
    exact ⟨hC α q hα (hαd.trans_le (min_le_left _ _)) hq_ge u hu,
      hH α q hα (hαd.trans_le (min_le_right _ _)) hq_ge u hu⟩
  · intro δ hδ hδR e he
    obtain ⟨d₁, hd₁, hd₁b, hann⟩ := uniform_rho_annuli hN hp hp2 hq₀ hδ hδR he
    obtain ⟨d₂, hd₂, _, hgb⟩ := uniform_bulk_g_tendsto hN hp hp2 hq₀ hδ hδR he
    refine ⟨min d₁ d₂, lt_min hd₁ hd₂, (min_le_left _ _).trans hd₁b,
      fun α q hα hαd hq_ge u hu => ?_⟩
    obtain ⟨hin, hout⟩ := hann α q hα (hαd.trans_le (min_le_left _ _)) hq_ge u hu
    have hgb' := hgb α q hα (hαd.trans_le (min_le_right _ _)) hq_ge u hu
    exact ⟨fun x hx => ⟨hin x hx, hgb' x hx⟩, hout⟩

end TF050
end
