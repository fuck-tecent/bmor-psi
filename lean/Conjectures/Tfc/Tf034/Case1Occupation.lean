import Conjectures.Tfc.Tf031.Rigidity

namespace Tf034Case1

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open Tf031Proof
open Tf031Proof.Control057
open scoped ENNReal
noncomputable section

theorem choose_box_eps {N : ℕ} {α q₀ : ℝ} (h : Range N α)
    (hq : 4 * (N : ℝ) / ((N : ℝ) + α) < q₀) (hq' : q₀ < 4) :
    ∃ ε : ℝ, 0 < ε ∧
      4 * (N : ℝ) / ((N : ℝ) + α) < q₀ - ε ∧
      q₀ + ε < 4 ∧
      4 / (q₀ - ε) - 2 / (q₀ + ε) < 1 := by
  have hNp : 0 < (N : ℝ) + α := add_pos h.npos h.pos
  have h2_lt_crit : (2 : ℝ) < 4 * (N : ℝ) / ((N : ℝ) + α) :=
    (lt_div_iff₀ hNp).mpr (by linarith [h.lt])
  have hq0_gt2 : 2 < q₀ := h2_lt_crit.trans hq
  let ε := min ((q₀ - 4 * (N : ℝ) / ((N : ℝ) + α)) / 2)
    (min ((4 - q₀) / 2) (min 1 (q₀ * (q₀ - 2) / 8)))
  have hε1 : 0 < (q₀ - 4 * (N : ℝ) / ((N : ℝ) + α)) / 2 := by linarith
  have hε2 : 0 < (4 - q₀) / 2 := by linarith
  have hε3 : 0 < q₀ * (q₀ - 2) / 8 := by nlinarith
  have hε : 0 < ε := lt_min hε1 (lt_min hε2 (lt_min zero_lt_one hε3))
  have hle1 : ε ≤ (q₀ - 4 * (N : ℝ) / ((N : ℝ) + α)) / 2 := min_le_left _ _
  have hle2 : ε ≤ (4 - q₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hle3 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle4 : ε ≤ q₀ * (q₀ - 2) / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hq1 : 4 * (N : ℝ) / ((N : ℝ) + α) < q₀ - ε := by linarith
  have hq2 : q₀ + ε < 4 := by linarith
  have hq1_pos : 0 < q₀ - ε := two_pos.trans (h2_lt_crit.trans hq1)
  have hq2_pos : 0 < q₀ + ε := by linarith
  have hratio : 4 / (q₀ - ε) - 2 / (q₀ + ε) < 1 := by
    have hsq : ε * ε ≤ ε := by nlinarith
    have hnum : 4 * (q₀ + ε) - 2 * (q₀ - ε) < (q₀ - ε) * (q₀ + ε) := by nlinarith
    rw [div_sub_div _ _ hq1_pos.ne' hq2_pos.ne', div_lt_one (mul_pos hq1_pos hq2_pos)]
    linarith
  exact ⟨ε, hε, hq1, hq2, hratio⟩

theorem band_box {N : ℕ} {α q₁ q₂ : ℝ} (h : Range N α)
    (hq₁ : 4 * (N : ℝ) / ((N : ℝ) + α) < q₁) (hq₁₂ : q₁ ≤ q₂)
    (hratio : 4 / q₁ - 2 / q₂ < 1) :
    ∃ m r t : ℝ, 2 < m ∧ Parameters.IsAdmissible ⟨N, α, m, q₁⟩ ∧
      0 < r ∧ r < 2 / q₂ ∧ 0 < q₁ * (1 + r) - 2 * m ∧
      t.HolderConjugate r⁻¹ ∧ ((N : ℝ) - α) * t < (N : ℝ) := by
  have hNp : 0 < (N : ℝ) + α := add_pos h.npos h.pos
  have h2_lt_crit : (2 : ℝ) < 4 * (N : ℝ) / ((N : ℝ) + α) :=
    (lt_div_iff₀ hNp).mpr (by linarith [h.lt])
  have hq1_pos : 0 < q₁ := two_pos.trans (h2_lt_crit.trans hq₁)
  have hq2_pos : 0 < q₂ := hq1_pos.trans_le hq₁₂
  have h0 := h.base_adm hq₁
  have h1 : (0 : ℝ) < α / (N : ℝ) := div_pos h.pos h.npos
  have h2 : (0 : ℝ) < 2 / q₂ := div_pos two_pos hq2_pos
  have h3 : 4 / q₁ - 1 < α / (N : ℝ) := by
    have hq1_mul : 4 * (N : ℝ) < q₁ * ((N : ℝ) + α) := (div_lt_iff₀ hNp).mp hq₁
    have hαN : α / (N : ℝ) + 1 = ((N : ℝ) + α) / (N : ℝ) := by
      have hNne := h.npos.ne'
      field_simp
      ring
    rw [sub_lt_iff_lt_add, hαN, div_lt_div_iff₀ hq1_pos h.npos]
    linarith
  have h4 : 4 / q₁ - 1 < 2 / q₂ := by linarith
  have hgap : max 0 (4 / q₁ - 1) < min (α / (N : ℝ)) (2 / q₂) :=
    max_lt (lt_min h1 h2) (lt_min h3 h4)
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_between hgap
  obtain ⟨hr0, hr_q1⟩ := max_lt_iff.mp hr_lo
  obtain ⟨hr_α, hr_q2⟩ := lt_min_iff.mp hr_hi
  have hr1 : r < 1 := hr_α.trans ((div_lt_one h.npos).mpr h.lt)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hconj : (1 - r)⁻¹.HolderConjugate r⁻¹ := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [← one_div]
      exact (one_lt_div h1r_pos).mpr (by linarith)
    · rw [inv_inv, inv_inv, sub_add_cancel]
  have htK : ((N : ℝ) - α) * (1 - r)⁻¹ < (N : ℝ) := by
    rw [← div_eq_mul_inv, div_lt_iff₀ h1r_pos]
    have hNr : r * (N : ℝ) < α := (lt_div_iff₀ h.npos).mp hr_α
    linarith
  have hu1 : (2 : ℝ) < q₁ * ((N : ℝ) + α) / (2 * (N : ℝ)) :=
    (lt_div_iff₀ (mul_pos two_pos h.npos)).mpr (by linarith only [(div_lt_iff₀ hNp).mp hq₁])
  have hu2 : (2 : ℝ) < q₁ * (1 + r) / 2 := by
    have h' : 4 / q₁ < 1 + r := by linarith
    have h'' : 4 < (1 + r) * q₁ := (div_lt_iff₀ hq1_pos).mp h'
    linarith
  obtain ⟨m, hm2, hm_hi⟩ := exists_between (lt_min hu1 hu2)
  obtain ⟨hm_adm, hm_gap⟩ := lt_min_iff.mp hm_hi
  have hadm : Parameters.IsAdmissible ⟨N, α, m, q₁⟩ := by
    refine ⟨h.dim, h.pos, h.lt, lt_trans h0.2.2.2.1 hm2, ?_⟩
    change 2 * (N : ℝ) * m / ((N : ℝ) + α) < q₁
    exact (div_lt_iff₀ hNp).mpr (by linarith only [(lt_div_iff₀ (mul_pos two_pos h.npos)).mp hm_adm])
  exact ⟨m, r, (1 - r)⁻¹, hm2, hadm, hr0, hr_q2, by linarith, hconj, htK⟩

theorem admissible_box {N : ℕ} {α m q₁ x q : ℝ}
    (hb : Parameters.IsAdmissible ⟨N, α, m, q₁⟩)
    (hx : 2 < x) (hxm : x ≤ m) (hq1 : q₁ ≤ q) :
    Parameters.IsAdmissible ⟨N, α, x, q⟩ := by
  refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, ?_⟩
  · change ((N : ℝ) + α) / (N : ℝ) < x
    exact ((div_lt_iff₀ hb.N_pos_real).mpr (by linarith [hb.2.2.1])).trans hx
  · change 2 * (N : ℝ) * x / ((N : ℝ) + α) < q
    have hle : 2 * (N : ℝ) * x / ((N : ℝ) + α) ≤ 2 * (N : ℝ) * m / ((N : ℝ) + α) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxm (mul_nonneg two_pos.le hb.N_pos_real.le))
        hb.N_add_alpha_pos.le
    exact hle.trans_lt (hb.2.2.2.2.trans_le hq1)

theorem indicator_localLq_eq (N : ℕ) {q q₁ : ℝ} (hq : 0 < q) (hq₁ : 0 < q₁) :
    localLq q (ballIndicator N 1) = localLq q₁ (ballIndicator N 1) := by
  simp only [localLq, indicator_power N hq, indicator_power N hq₁]

theorem indicator_localEnergy_le {N : ℕ} {α x m q q₁ : ℝ}
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q) :
    localEnergy ⟨N, α, x, q⟩ (ballIndicator N 1) ≤
      localEnergy ⟨N, α, m, q₁⟩ (ballIndicator N 1) := by
  have hq0 : 0 < q := hq₁.trans_le hq
  unfold localEnergy
  rw [indicator_localLq_eq N hq0 hq₁]
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_left (localLq_nonneg q₁ (ballIndicator N 1)) hq₁ hq)

theorem indicator_interaction_box {N : ℕ} {α x m q q₁ : ℝ}
    (hx : 0 < x) (hm : 0 < m) :
    interaction ⟨N, α, x, q⟩ (ballIndicator N 1) =
      interaction ⟨N, α, m, q₁⟩ (ballIndicator N 1) := by
  simp only [interaction, potential, indicator_power N hx, indicator_power N hm]

theorem indicator_scale_box {N : ℕ} {α x m q q₁ : ℝ}
    (ha : Parameters.IsAdmissible ⟨N, α, x, q⟩)
    (hb : Parameters.IsAdmissible ⟨N, α, m, q₁⟩)
    (hx : x ≤ m) (hq : q₁ ≤ q) :
    originalRestoringScale ⟨N, α, x, q⟩ (ballIndicator N 1) ≤
      originalRestoringScale ⟨N, α, m, q₁⟩ (ballIndicator N 1) := by
  let w := ballIndicator N 1
  have hwa : AdmissibleFunction ⟨N, α, x, q⟩ w :=
    ⟨ballIndicator_memLp _ _ _, ballIndicator_memLp _ _ _⟩
  have hwb : AdmissibleFunction ⟨N, α, m, q₁⟩ w :=
    ⟨ballIndicator_memLp _ _ _, ballIndicator_memLp _ _ _⟩
  have hCa := hwa.localEnergy_pos ha (oneBall_nz N)
  have hD := hwb.interaction_pos hb (oneBall_nz N)
  have hn := hb.N_pos_real
  have hden := mul_pos hb.N_add_alpha_pos hD
  have hCle : localEnergy ⟨N, α, x, q⟩ w ≤ localEnergy ⟨N, α, m, q₁⟩ w :=
    indicator_localEnergy_le hb.q_pos hq
  change (2 * x * (N : ℝ) * localEnergy ⟨N, α, x, q⟩ w /
      (((N : ℝ) + α) * interaction ⟨N, α, x, q⟩ w)) ^ α⁻¹ ≤
    (2 * m * (N : ℝ) * localEnergy ⟨N, α, m, q₁⟩ w /
      (((N : ℝ) + α) * interaction ⟨N, α, m, q₁⟩ w)) ^ α⁻¹
  rw [indicator_interaction_box (m := m) (q₁ := q₁) ha.p_pos hb.p_pos]
  refine Real.rpow_le_rpow ?_ ?_ (inv_nonneg.mpr hb.alpha_pos.le)
  · exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le ha.p_pos.le) hn.le) hCa.le) hden.le
  · refine div_le_div_of_nonneg_right ?_ hden.le
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx two_pos.le) hn.le)
      hCle hCa.le (mul_nonneg (mul_nonneg two_pos.le hb.p_pos.le) hn.le)

theorem ground_budget_box {N : ℕ} {α x m q q₁ : ℝ}
    (hb : Parameters.IsAdmissible ⟨N, α, m, q₁⟩) (hx : x ≤ m) (hq : q₁ ≤ q)
    {u : Profile N} (hu : IsGroundState ⟨N, α, x, q⟩ u) :
    localEnergy ⟨N, α, x, q⟩ u ≤ budget N α m q₁ := by
  have ha := hu.isAdmissible
  let w := ballIndicator N 1
  have hw : AdmissibleFunction ⟨N, α, x, q⟩ w :=
    ⟨ballIndicator_memLp _ _ _, ballIndicator_memLp _ _ _⟩
  have hCa := hw.localEnergy_pos ha (oneBall_nz N)
  have hDa := hw.interaction_pos ha (oneBall_nz N)
  have hs := originalRestoringScale_pos ha w hCa hDa
  have hp := original_restoration_competitor ha w hw (oneBall_nz N) hCa hDa
  have he := hu.minimizes _ hp
  rw [hu.isPohozaevCompetitor.energy_eq_local ha, hp.energy_eq_local ha,
    localEnergy_dilate _ _ hs] at he
  have hle := (mul_le_mul_iff_right₀ (div_pos ha.alpha_pos ha.N_add_alpha_pos)).mp he
  have hsc := indicator_scale_box ha hb hx hq
  have hCle : localEnergy ⟨N, α, x, q⟩ w ≤ localEnergy ⟨N, α, m, q₁⟩ w :=
    indicator_localEnergy_le hb.q_pos hq
  have hwb : AdmissibleFunction ⟨N, α, m, q₁⟩ w :=
    ⟨ballIndicator_memLp _ _ _, ballIndicator_memLp _ _ _⟩
  have hCb := hwb.localEnergy_pos hb (oneBall_nz N)
  have hDb := hwb.interaction_pos hb (oneBall_nz N)
  have hsb := originalRestoringScale_pos hb w hCb hDb
  exact hle.trans (mul_le_mul (pow_le_pow_left₀ hs.le hsc N) hCle hCa.le (pow_nonneg hsb.le N))

set_option maxHeartbeats 500000 in
theorem cost_bound_box {N : ℕ} {α m q₁ q₂ : ℝ} {v : P} {s : Y}
    (hs : actual N α v s) (h : Range N α)
    (hb : Parameters.IsAdmissible ⟨N, α, m, q₁⟩)
    (hp : Control057.p v ≤ m) (hq₁ : q₁ ≤ Control057.q v) (hq₂ : Control057.q v ≤ q₂) :
    massL2 (phys N α v s) + localLq (Control057.q v) (phys N α v s) ≤
      (2 + q₂) * budget N α m q₁ := by
  have hu : IsGroundState ⟨N, α, Control057.p v, Control057.q v⟩ (phys N α v s) := hs.ground h
  have hco := ground_budget_box (u := phys N α v s) hb hp hq₁ hu
  have hmb := mass_bound_of_cost (a := ⟨N, α, Control057.p v, Control057.q v⟩) hu hco
  have hbp : 0 ≤ budget N α m q₁ := (budget_pos hb).le
  exact hmb.trans (mul_le_mul_of_nonneg_right (by linarith) hbp)

set_option maxHeartbeats 500000 in
theorem uniform_density_box {N : ℕ} {α q₁ q₂ : ℝ} {e : Space N} {T : E →L[ℝ] E}
    (h : Range N α) (he : ‖e‖ = 1) (ht : Kernel N α e T)
    (hq₁ : 4 * (N : ℝ) / ((N : ℝ) + α) < q₁) (hq₁₂ : q₁ ≤ q₂)
    (hratio : 4 / q₁ - 2 / q₂ < 1) :
    ∃ m R B : ℝ, 2 < m ∧ Parameters.IsAdmissible ⟨N, α, m, q₁⟩ ∧ 1 ≤ R ∧ 1 ≤ B ∧
      ∀ {v s}, actual N α v s → Control057.p v ≤ m →
        q₁ ≤ Control057.q v → Control057.q v ≤ q₂ →
        rad α v s ≤ R ∧ ‖density v s‖ ≤ B := by
  obtain ⟨m, r, t, h2, hb, hr0, hr_q2, hg0, hconj, htK⟩ := band_box h hq₁ hq₁₂ hratio
  let A := (2 + q₂) * budget N α m q₁
  let R := capPower ((N : ℝ) - α) (edgeCoeff N α e * A)
  let S := (∫ y, (K0 N α y) ^ t ∂coreMeasure N R) + A
  let g := q₁ * (1 + r) - 2 * m
  let L := capPower g S
  have hR : 1 ≤ R := capPower_one (sub_pos.mpr h.lt) _
  have hL : 1 ≤ L := capPower_one hg0 _
  have hmq1 : m < q₁ := hb.q_gt_p
  have hq2_pos : 0 < q₂ := hb.q_pos.trans_le hq₁₂
  refine ⟨m, R, L ^ q₂, h2, hb, hR, Real.one_le_rpow hL hq2_pos.le, ?_⟩
  intro v s hs hp hqv1 hqv2
  have hv := h.valid hs.1
  have hk := cost_bound_box hs h hb hp hqv1 hqv2
  have hM : localLq (Control057.p v) (phys N α v s) ≤ A :=
    (massLp_le (hs.ground h) hv.p_gt.le).trans hk
  have hr : rad α v s ≤ R :=
    capPower_bound (sub_pos.mpr h.lt) le_rfl (hs.rad_pos h).le
      ((hs.radius_power h he ht).trans (mul_le_mul_of_nonneg_left hM (h.edgeCoeff_pos e).le))
  have hh : localLq (Control057.q v) (phys N α v s) ≤ A :=
    (le_add_of_nonneg_left (massL2_nonneg _)).trans hk
  let d := Control057.q v * r
  have hd : 0 < d := mul_pos hv.q_pos hr0
  have hdp : d < Control057.p v := by
    have hq2r : q₂ * r < 2 := by
      have h' := (lt_div_iff₀ hq2_pos).mp hr_q2
      linarith
    have hd2 : d < 2 := (mul_le_mul_of_nonneg_right hqv2 hr0.le).trans_lt hq2r
    exact hd2.trans hv.p_gt
  have hconj_v : t.HolderConjugate (Control057.q v / d) := by
    have heq : Control057.q v / d = r⁻¹ := by
      dsimp only [d]
      have hqv0 := hv.q_pos.ne'
      have hrne := hr0.ne'
      field_simp
    rwa [heq]
  have hgain : g ≤ Control057.q v - Control057.p v - (Control057.p v - d) := by
    dsimp only [g, d]
    nlinarith
  have hp0 := hs.shape.peak_pos hv
  have hpL : peak v s ≤ L :=
    capPower_bound hg0 hgain hp0.le
      ((hs.peak_power h hd hdp hconj_v htK hr).trans (add_le_add le_rfl hh))
  have hpq2 : Control057.p v ≤ q₂ := hp.trans (hmq1.le.trans hq₁₂)
  exact ⟨hr, (hs.shape.density_max hv).trans
    ((Real.rpow_le_rpow hp0.le hpL hv.p_pos.le).trans
      (Real.rpow_le_rpow_of_exponent_le hL hpq2))⟩

theorem uniform_states_box {N : ℕ} {α q₁ q₂ : ℝ} {e : Space N} {T : E →L[ℝ] E}
    (h : Range N α) (he : ‖e‖ = 1) (ht : Kernel N α e T)
    (hq₁ : 4 * (N : ℝ) / ((N : ℝ) + α) < q₁) (hq₁₂ : q₁ ≤ q₂)
    (hq₂4 : q₂ < 4) (hratio : 4 / q₁ - 2 / q₂ < 1) :
    ∃ m C : ℝ, 2 < m ∧ Parameters.IsAdmissible ⟨N, α, m, q₁⟩ ∧ 1 ≤ C ∧
      ∀ {v s}, actual N α v s → Control057.p v ≤ m →
        q₁ ≤ Control057.q v → Control057.q v ≤ q₂ →
        Transfer031.State T (Control057.p v) (Control057.q v) C
          (stretch α v s) (density v s) := by
  obtain ⟨m, R, B, h2, hb, _, hB, hbound⟩ := uniform_density_box h he ht hq₁ hq₁₂ hratio
  have hq2_pos : 0 < q₂ := hb.q_pos.trans_le hq₁₂
  let δ := (4 - q₂) / q₂
  let J := capPower δ (‖T‖ * B)
  let K := capPower δ (R ^ α)
  let C := max B (max J K)
  have hC : 1 ≤ C := hB.trans (le_max_left _ _)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hq₂4) hq2_pos
  refine ⟨m, C, h2, hb, hC, ?_⟩
  intro v s hs hp hqv1 hqv2
  obtain ⟨hr, hy⟩ := hbound hs hp hqv1 hqv2
  have hv := h.valid hs.1
  have hq4 : Control057.q v < 4 := hqv2.trans_lt hq₂4
  have hδ_le : δ ≤ (4 - Control057.q v) / Control057.q v := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hq2_pos hv.q_pos]
    nlinarith
  have hg : δ ≤ Transfer031.ν (Control057.p v) (Control057.q v) - 1 :=
    hδ_le.trans (hv.exp_lower hq4)
  have hc := hs.stretch_pos h
  have hi : (stretch α v s)⁻¹ ≤ J :=
    capPower_bound hδ hg (inv_nonneg.mpr hc.le) (hs.inv_power h he ht hq4 hy)
  have hu : stretch α v s ≤ K := capPower_bound hδ hg hc.le
    ((hs.stretch_eq h hq4).le.trans (Real.rpow_le_rpow (hs.rad_pos h).le hr h.pos.le))
  refine ⟨?_, hu.trans ((le_max_right J K).trans (le_max_right B _)),
    hy.trans (le_max_left _ _), ?_, hs.shape.density_anti hv, ?_, ?_⟩
  · rw [one_div]
    exact inv_le_of_inv_le₀ hc (hi.trans ((le_max_left J K).trans (le_max_right B _)))
  · rw [hv.rho_id]
    exact hs.shape.density_floor hv
  · rw [hv.rho_id]
    exact hs.shape.density_tip v
  · intro r
    rw [hs.stretch_eq h hq4]
    exact hs.density_eq h he ht r

end
end

theorem occupied_box {N : ℕ} {α q₀ : ℝ}
    (hN : 1 ≤ N) (hα : 0 < α) (ha : α < min 2 (N : ℝ))
    (hq : 4 * (N : ℝ) / ((N : ℝ) + α) < q₀) (hq' : q₀ < 4) :
    ∃ (e : TfcTf000.Space N) (T : Tf031Proof.Transfer031.E →L[ℝ] Tf031Proof.Transfer031.E)
      (η ε C : ℝ),
      ‖e‖ = 1 ∧ Tf031Proof.Transfer031.Samples N α e T ∧ IsCompactOperator T ∧
      0 < η ∧ 0 < ε ∧ 1 ≤ C ∧
      (∀ p q : ℝ, 2 < p → p < 2 + η → |q - q₀| < ε →
        TfcTf000.Parameters.IsAdmissible ⟨N, α, p, q⟩ ∧
        ∀ u v : TfcTf000.Profile N,
          TfcTf000.IsGroundState ⟨N, α, p, q⟩ u →
          TfcTf000.IsGroundState ⟨N, α, p, q⟩ v →
          (¬ ∃ a : TfcTf000.Space N, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x - a)) →
          ∃ (c d : ℝ) (y z : Tf031Proof.Transfer031.E),
            Tf031Proof.Transfer031.State T p q C c y ∧
            Tf031Proof.Transfer031.State T p q C d z ∧
            ¬ (c = d ∧ y = z)) := by
  have h : Tf031Proof.Control057.Range N α := ⟨hN, hα, (lt_min_iff.mp ha).2⟩
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨e, he⟩ := exists_norm_eq (TfcTf000.Space N) zero_le_one
  obtain ⟨T, ht, hk⟩ := h.kernel he
  obtain ⟨ε, hε, hq₁, hq₂, hratio⟩ := choose_box_eps h hq hq'
  have hq₁₂ : q₀ - ε ≤ q₀ + ε := by linarith
  obtain ⟨m, C, h2, hb, hC, hstate⟩ :=
    uniform_states_box h he ht hq₁ hq₁₂ hq₂ hratio
  refine ⟨e, T, m - 2, ε, C, he, ?_, hk, sub_pos.mpr h2, hε, hC, ?_⟩
  · intro f r
    rw [ht]
    simp_rw [Tf031Proof.Control057.atI_norm]
    rfl
  · intro x z hx hxm hzq
    have hzq_lo : q₀ - ε < z := by linarith [(abs_lt.mp hzq).1]
    have hzq_hi : z < q₀ + ε := by linarith [(abs_lt.mp hzq).2]
    have hxm' : x ≤ m := by linarith
    have hadm : TfcTf000.Parameters.IsAdmissible ⟨N, α, x, z⟩ :=
      admissible_box hb hx hxm' hzq_lo.le
    refine ⟨hadm, ?_⟩
    intro u w hu hw hne
    have hx0 : 0 < x := two_pos.trans hx
    have hq_adm : 2 * (N : ℝ) * x / ((N : ℝ) + α) < z := hadm.2.2.2.2
    have hd := Tf031Proof.Control057.shape_D h hx hq_adm
    let v := Tf031Proof.Control057.shapePar x z
    have hpx : Tf031Proof.Control057.p v = x := Tf031Proof.Control057.shape_p hx0 z
    have hqz : Tf031Proof.Control057.q v = z := Tf031Proof.Control057.shape_q hx0 z
    have hp : Tf031Proof.Control057.p v ≤ m := by rw [hpx]; exact hxm'
    have hqv1 : q₀ - ε ≤ Tf031Proof.Control057.q v := by rw [hqz]; exact hzq_lo.le
    have hqv2 : Tf031Proof.Control057.q v ≤ q₀ + ε := by rw [hqz]; exact hzq_hi.le
    have hu' : TfcTf000.IsGroundState (Tf031Proof.Control057.par N α v) u := by
      change TfcTf000.IsGroundState ⟨N, α, Tf031Proof.Control057.p v, Tf031Proof.Control057.q v⟩ u
      rw [hpx, hqz]
      exact hu
    have hw' : TfcTf000.IsGroundState (Tf031Proof.Control057.par N α v) w := by
      change TfcTf000.IsGroundState ⟨N, α, Tf031Proof.Control057.p v, Tf031Proof.Control057.q v⟩ w
      rw [hpx, hqz]
      exact hw
    obtain ⟨s, t, hs, ht', hne'⟩ := h.actual_pair hd hu' hw' hne
    have hs' := hstate hs hp hqv1 hqv2
    have ht'' := hstate ht' hp hqv1 hqv2
    have hqv4 : Tf031Proof.Control057.q v < 4 := hqv2.trans_lt hq₂
    refine ⟨Tf031Proof.Control057.stretch α v s, Tf031Proof.Control057.stretch α v t,
      Tf031Proof.Control057.density v s, Tf031Proof.Control057.density v t, ?_, ?_, ?_⟩
    · rw [← hpx, ← hqz]
      exact hs'
    · rw [← hpx, ← hqz]
      exact ht''
    · exact fun hst => hne' (hs.state_injective ht' h hqv4 hst.1 hst.2)

end Tf034Case1
