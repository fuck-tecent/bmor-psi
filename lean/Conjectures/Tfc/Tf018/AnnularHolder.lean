import Conjectures.Tfc.Tf004.LargeQUniqueness

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf018

open TfcTf000 TfcTf000.SmallSetInteraction TfcTf000.PotentialRegularity
open TfcTf000.Endpoint TfcTf000.BoundaryScalar TfcTf000.RadialBoundary TfcTf000.LargeQ

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

private theorem rpow_sub_le_of_le {p M s t : ℝ} (hp : 0 < p)
    (hs1 : 1 ≤ s) (hst : s ≤ t) (htM : t ≤ M) :
    0 ≤ t ^ p - s ^ p ∧
      t ^ p - s ^ p ≤ p * M ^ p * (Real.log t - Real.log s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have ht0 : 0 < t := hs0.trans_le hst
  have hlog : 0 ≤ Real.log t - Real.log s :=
    sub_nonneg.mpr (Real.log_le_log hs0 hst)
  have hpow_le : s ^ p ≤ t ^ p := Real.rpow_le_rpow hs0.le hst hp.le
  have htM_pow : t ^ p ≤ M ^ p := Real.rpow_le_rpow ht0.le htM hp.le
  let u : ℝ := p * (Real.log t - Real.log s)
  have hu0 : 0 ≤ u := mul_nonneg hp.le hlog
  have hfactor : s ^ p = t ^ p * Real.exp (-u) := by
    rw [Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos ht0, ← Real.exp_add]
    congr 1
    dsimp [u]
    ring
  have hexp_bound : 1 - Real.exp (-u) ≤ u := by
    linarith [Real.add_one_le_exp (-u)]
  refine ⟨sub_nonneg.mpr hpow_le, ?_⟩
  calc
    t ^ p - s ^ p = t ^ p * (1 - Real.exp (-u)) := by
      rw [hfactor]
      ring
    _ ≤ t ^ p * u :=
      mul_le_mul_of_nonneg_left hexp_bound (Real.rpow_nonneg ht0.le p)
    _ ≤ M ^ p * u := mul_le_mul_of_nonneg_right htM_pow hu0
    _ = p * M ^ p * (Real.log t - Real.log s) := by
      dsimp [u]
      ring

private theorem abs_rpow_sub_le {p M a b : ℝ} (hp : 0 < p)
    (ha1 : 1 ≤ a) (haM : a ≤ M) (hb1 : 1 ≤ b) (hbM : b ≤ M) :
    |a ^ p - b ^ p| ≤ p * M ^ p * |Real.log a - Real.log b| := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  rcases le_total b a with hba | hab
  · obtain ⟨hnn, hle⟩ := rpow_sub_le_of_le hp hb1 hba haM
    have hlog : 0 ≤ Real.log a - Real.log b :=
      sub_nonneg.mpr (Real.log_le_log hb0 hba)
    rw [abs_of_nonneg hnn, abs_of_nonneg hlog]
    exact hle
  · obtain ⟨hnn, hle⟩ := rpow_sub_le_of_le hp ha1 hab hbM
    have hlog : 0 ≤ Real.log b - Real.log a :=
      sub_nonneg.mpr (Real.log_le_log ha0 hab)
    rw [abs_sub_comm (a ^ p) (b ^ p), abs_sub_comm (Real.log a) (Real.log b),
      abs_of_nonneg hnn, abs_of_nonneg hlog]
    exact hle

private theorem log_sub_le_of_le {c w u : ℝ} (hc : 0 < c) (hcw : c ≤ w) (hwu : w ≤ u) :
    0 ≤ Real.log u - Real.log w ∧ Real.log u - Real.log w ≤ (u - w) / c := by
  have hw0 : 0 < w := hc.trans_le hcw
  have hu0 : 0 < u := hw0.trans_le hwu
  refine ⟨sub_nonneg.mpr (Real.log_le_log hw0 hwu), ?_⟩
  calc
    Real.log u - Real.log w = Real.log (u / w) := (Real.log_div hu0.ne' hw0.ne').symm
    _ ≤ u / w - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hw0)
    _ = (u - w) / w := div_sub_one hw0.ne'
    _ ≤ (u - w) / c := div_le_div_of_nonneg_left (sub_nonneg.mpr hwu) hc hcw

private theorem abs_log_sub_le {c u w : ℝ} (hc : 0 < c) (hcu : c ≤ u) (hcw : c ≤ w) :
    |Real.log u - Real.log w| ≤ |u - w| / c := by
  rcases le_total w u with hwu | huw
  · obtain ⟨hnn, hle⟩ := log_sub_le_of_le hc hcw hwu
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hwu)]
    exact hle
  · obtain ⟨hnn, hle⟩ := log_sub_le_of_le hc hcu huw
    rw [abs_sub_comm (Real.log u) (Real.log w), abs_sub_comm u w,
      abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr huw)]
    exact hle

private theorem exists_densityPotential_oscillation_bound
    {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r0 : ℝ, 0 < r0 ∧ r0 ≤ 1 / 2 ∧
      ∀ (rho : Profile N) (K : ℝ),
        Integrable rho (lebesgue N) →
        (∀ y, y ∉ unitBall N → rho y = 0) →
        0 ≤ K →
        (∀ y, ‖rho y‖ ≤ K) →
        ∀ {x e : Space N},
          x ∈ closedUnitBall N → e ∈ closedUnitBall N → ‖x - e‖ ≤ r0 →
          |densityPotential N alpha rho x - densityPotential N alpha rho e| ≤ ε * K := by
  have hcont0 : ContinuousAt (fun d : ℝ => d ^ alpha * kernelMassOne N alpha) 0 :=
    ((Real.continuous_rpow_const ha.le).mul_const (kernelMassOne N alpha)).continuousAt
  obtain ⟨d0, hd0, hed0⟩ := Metric.continuousAt_iff.1 hcont0 (ε / 4) (by linarith)
  let δ : ℝ := min 1 (d0 / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos hd0)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδd0 : dist δ (0 : ℝ) < d0 := by
    rw [dist_zero_right, Real.norm_of_nonneg hδ.le]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hδ_nonneg : 0 ≤ δ ^ alpha * kernelMassOne N alpha :=
    mul_nonneg (Real.rpow_nonneg hδ.le _) (kernelMassOne_nonneg ha haN)
  have hδ_err : δ ^ alpha * kernelMassOne N alpha < ε / 4 := by
    simpa only [Real.zero_rpow ha.ne', zero_mul, dist_zero_right,
      Real.norm_of_nonneg hδ_nonneg] using hed0 hδd0
  have hvol : 0 < ballVolume N := ballVolume_pos N
  let η : ℝ := ε / (2 * ballVolume N)
  have hη : 0 < η := div_pos hε (mul_pos two_pos hvol)
  have huc : UniformContinuousOn (clippedKernel N alpha δ)
      (Metric.closedBall (0 : Space N) 2) :=
    (isCompact_closedBall (0 : Space N) 2).uniformContinuousOn_of_continuous
      (clippedKernel_continuous hδ).continuousOn
  obtain ⟨r1, hr1, hur1⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  let r0 : ℝ := min (1 / 2) (r1 / 2)
  have hr0_pos : 0 < r0 := lt_min (by norm_num) (half_pos hr1)
  have hr0_half : r0 ≤ 1 / 2 := min_le_left _ _
  have hr0_lt : r0 < r1 := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨r0, hr0_pos, hr0_half, ?_⟩
  intro rho K hrho hsupp hK hbound x e hx he hxe
  have hx_dist : dist x (0 : Space N) < (4 : ℝ) / 2 := by
    have hxn : ‖x‖ ≤ 1 := by
      simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using hx
    rw [dist_zero_right]
    linarith
  have he_dist : dist e (0 : Space N) < (4 : ℝ) / 2 := by
    have hen : ‖e‖ ≤ 1 := by
      simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using he
    rw [dist_zero_right]
    linarith
  have hlocal : ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball (0 : Space N) 4 → ‖rho y‖ ≤ K :=
    Eventually.of_forall (fun y _ => hbound y)
  have hx_err := (densityPotential_clipped_error hN ha haN hrho
    (x0 := (0 : Space N)) (R := 4) (K := K) (δ := δ)
    (by norm_num) hK hlocal hδ (by linarith) hx_dist).2
  have he_err := (densityPotential_clipped_error hN ha haN hrho
    (x0 := (0 : Space N)) (R := 4) (K := K) (δ := δ)
    (by norm_num) hK hlocal hδ (by linarith) he_dist).2
  have hx_int := clippedPotential_row_integrable ha haN hδ hrho x
  have he_int := clippedPotential_row_integrable ha haN hδ hrho e
  let maj : Profile N := fun y => (η * K) * Endpoint.ballIndicator N y
  have hmaj_int : Integrable maj (lebesgue N) :=
    (Endpoint.ballIndicator_integrable N).const_mul (η * K)
  have hpw : ∀ y : Space N,
      ‖(clippedKernel N alpha δ (x - y) - clippedKernel N alpha δ (e - y)) * rho y‖ ≤
        maj y := by
    intro y
    by_cases hy : y ∈ unitBall N
    · have hxn : ‖x‖ ≤ 1 := by
        simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using hx
      have hen : ‖e‖ ≤ 1 := by
        simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using he
      have hyn : ‖y‖ < 1 := by
        simpa only [unitBall, Metric.mem_ball, dist_zero_right] using hy
      have hxy_mem : x - y ∈ Metric.closedBall (0 : Space N) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [norm_sub_le x y]
      have hey_mem : e - y ∈ Metric.closedBall (0 : Space N) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [norm_sub_le e y]
      have hd_lt : dist (x - y) (e - y) < r1 := by
        rw [dist_eq_norm, sub_sub_sub_cancel_right]
        exact hxe.trans_lt hr0_lt
      have hk_lt : ‖clippedKernel N alpha δ (x - y) - clippedKernel N alpha δ (e - y)‖ ≤ η := by
        rw [← dist_eq_norm]
        exact (hur1 (x - y) hxy_mem (e - y) hey_mem hd_lt).le
      simp only [maj, Endpoint.ballIndicator, indicator_of_mem hy, mul_one, norm_mul]
      exact mul_le_mul hk_lt (hbound y) (norm_nonneg _) hη.le
    · simp only [maj, Endpoint.ballIndicator, indicator_of_notMem hy, hsupp y hy,
        mul_zero, norm_zero, le_refl]
  have hclip_eq : clippedPotential N alpha δ rho x - clippedPotential N alpha δ rho e =
      ∫ y, (clippedKernel N alpha δ (x - y) - clippedKernel N alpha δ (e - y)) * rho y
        ∂lebesgue N := by
    unfold clippedPotential
    rw [← integral_sub hx_int he_int]
    exact integral_congr_ae (Eventually.of_forall (fun y => (sub_mul _ _ _).symm))
  have hclip_err :
      ‖clippedPotential N alpha δ rho x - clippedPotential N alpha δ rho e‖ ≤
        (ε / 2) * K := by
    rw [hclip_eq]
    calc
      ‖∫ y, (clippedKernel N alpha δ (x - y) - clippedKernel N alpha δ (e - y)) * rho y
          ∂lebesgue N‖ ≤ ∫ y, maj y ∂lebesgue N :=
        norm_integral_le_of_norm_le hmaj_int (Eventually.of_forall hpw)
      _ = (η * K) * ballVolume N := by
        dsimp [maj]
        rw [integral_const_mul, Endpoint.ballIndicator_integral]
      _ = (ε / 2) * K := by
        dsimp [η]
        field_simp [hvol.ne']
  have hx_err' : ‖densityPotential N alpha rho x - clippedPotential N alpha δ rho x‖ ≤
      K * (ε / 4) := by
    calc
      ‖densityPotential N alpha rho x - clippedPotential N alpha δ rho x‖ ≤
          K * (δ ^ alpha * kernelMassOne N alpha) := by
        simpa only [mul_assoc] using hx_err
      _ ≤ K * (ε / 4) := mul_le_mul_of_nonneg_left hδ_err.le hK
  have he_err' : ‖clippedPotential N alpha δ rho e - densityPotential N alpha rho e‖ ≤
      K * (ε / 4) := by
    rw [norm_sub_rev]
    calc
      ‖densityPotential N alpha rho e - clippedPotential N alpha δ rho e‖ ≤
          K * (δ ^ alpha * kernelMassOne N alpha) := by
        simpa only [mul_assoc] using he_err
      _ ≤ K * (ε / 4) := mul_le_mul_of_nonneg_left hδ_err.le hK
  rw [← Real.norm_eq_abs]
  have hsplit : densityPotential N alpha rho x - densityPotential N alpha rho e =
      (densityPotential N alpha rho x - clippedPotential N alpha δ rho x) +
      ((clippedPotential N alpha δ rho x - clippedPotential N alpha δ rho e) +
       (clippedPotential N alpha δ rho e - densityPotential N alpha rho e)) := by
    ring
  rw [hsplit]
  have htri1 := norm_add_le
    (densityPotential N alpha rho x - clippedPotential N alpha δ rho x)
    ((clippedPotential N alpha δ rho x - clippedPotential N alpha δ rho e) +
     (clippedPotential N alpha δ rho e - densityPotential N alpha rho e))
  have htri2 := norm_add_le
    (clippedPotential N alpha δ rho x - clippedPotential N alpha δ rho e)
    (clippedPotential N alpha δ rho e - densityPotential N alpha rho e)
  linarith

private theorem densityPotential_unitBall_bound
    {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {rho : Profile N} (hrho : Integrable rho (lebesgue N))
    (hsupp : ∀ y, y ∉ unitBall N → rho y = 0)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ y, ‖rho y‖ ≤ K) (x : Space N) :
    |densityPotential N alpha rho x| ≤
      K * (smallSetConstant N alpha * (ballVolume N) ^ (alpha / (N : ℝ))) := by
  have h := (densityPotential_row_bound hN ha haN (unitBall_measurable N)
    measure_ball_lt_top.ne (ballVolume_pos N) hrho.aestronglyMeasurable
    (Eventually.of_forall hsupp) hK (Eventually.of_forall hbound) x).2
  rw [← Real.norm_eq_abs]
  simpa only [ballVolume, mul_assoc] using h

theorem exists_annular_logRatio_quarter_bound
    (N : ℕ) (hN : 1 ≤ N) (alpha p M : ℝ)
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp2 : 2 < p) (hM : 1 ≤ M) :
    ∃ r0 : ℝ, 0 < r0 ∧ r0 ≤ 1 / 2 ∧
      ∀ q : ℝ, (2 * p + TfcTf000.LargeQ.threshold p) / 2 ≤ q →
        q < TfcTf000.LargeQ.threshold p →
        let params : TfcTf000.Parameters := ⟨N, alpha, p, q⟩
        ∀ {u1 u2 : TfcTf000.Profile N}
          (hu1 : TfcTf000.IsGroundState params u1)
          (hu2 : TfcTf000.IsGroundState params u2)
          (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
          (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2),
          (∀ y ∈ TfcTf000.LargeQ.closedUnitBall N,
            TfcTf000.LargeQ.innerProfile (params := params) w1 y ≤ M) →
          (∀ y ∈ TfcTf000.LargeQ.closedUnitBall N,
            TfcTf000.LargeQ.innerProfile (params := params) w2 y ≤ M) →
          ∀ {A B : ℝ}, A ≤ 0 → 0 ≤ B →
            (∀ y ∈ TfcTf000.LargeQ.closedUnitBall N,
              A ≤ TfcTf000.LargeQ.profileLogRatio
                (TfcTf000.LargeQ.innerProfile (params := params) w1)
                (TfcTf000.LargeQ.innerProfile (params := params) w2) y) →
            (∀ y ∈ TfcTf000.LargeQ.closedUnitBall N,
              TfcTf000.LargeQ.profileLogRatio
                (TfcTf000.LargeQ.innerProfile (params := params) w1)
                (TfcTf000.LargeQ.innerProfile (params := params) w2) y ≤ B) →
            ∀ x ∈ TfcTf000.LargeQ.closedUnitBall N, 1 - r0 ≤ ‖x‖ →
              |TfcTf000.LargeQ.profileLogRatio
                (TfcTf000.LargeQ.innerProfile (params := params) w1)
                (TfcTf000.LargeQ.innerProfile (params := params) w2) x| ≤ (B - A) / 4 := by
  have hp0 : 0 < p := by linarith
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hMp : 0 < M ^ p := Real.rpow_pos_of_pos hM0 p
  let C_up : ℝ := smallSetConstant N alpha * (ballVolume N) ^ (alpha / (N : ℝ))
  have hCup : 0 < C_up :=
    mul_pos (smallSetConstant_pos ha haN) (Real.rpow_pos_of_pos (ballVolume_pos N) _)
  let c0 : ℝ := rieszConstant N alpha * (2 : ℝ) ^ (alpha - (N : ℝ)) * ballVolume N
  have hc0 : 0 < c0 :=
    mul_pos (mul_pos (rieszConstant_pos ha haN) (Real.rpow_pos_of_pos two_pos _))
      (ballVolume_pos N)
  have hc0_sq : 0 < c0 ^ 2 := sq_pos_of_pos hc0
  let D_const : ℝ := 2 * C_up * p * (M ^ p) ^ 2 / c0 ^ 2
  have hD_pos : 0 < D_const :=
    div_pos (mul_pos (mul_pos (mul_pos two_pos hCup) hp0) (sq_pos_of_pos hMp)) hc0_sq
  let ε : ℝ := (p - 2) / (4 * D_const)
  have hε : 0 < ε := div_pos (sub_pos.mpr hp2) (mul_pos (by norm_num) hD_pos)
  obtain ⟨r0, hr0_pos, hr0_half, hosc⟩ :=
    exists_densityPotential_oscillation_bound hN ha haN hε
  refine ⟨r0, hr0_pos, hr0_half, ?_⟩
  intro q hq_low _hq_high params u1 u2 hu1 hu2 w1 w2 hM1 hM2 A B hA0 hB0 hA_low hB_high x hx hxr0
  have ht2p : 2 * p < threshold p := threshold_gt_two_mul hp2
  have h2pq : 2 * p < q := by linarith
  have hpq : p < q := by linarith
  have hBA : 0 ≤ B - A := by linarith
  let v1 : Profile N := innerProfile (params := params) w1
  let v2 : Profile N := innerProfile (params := params) w2
  have h1C : ContinuousOn v1 (closedUnitBall N) :=
    innerProfile_continuousOn (params := params) w1 hu1 hp2
  have h2C : ContinuousOn v2 (closedUnitBall N) :=
    innerProfile_continuousOn (params := params) w2 hu2 hp2
  have h1_ge : ∀ y ∈ closedUnitBall N, 1 ≤ v1 y :=
    fun y hy => (innerProfile_floor_and_equation (params := params) w1 hu1 hp2 hy).1
  have h2_ge : ∀ y ∈ closedUnitBall N, 1 ≤ v2 y :=
    fun y hy => (innerProfile_floor_and_equation (params := params) w2 hu2 hp2 hy).1
  have hxn_le : ‖x‖ ≤ 1 := by
    simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using hx
  have hx_pos : 0 < ‖x‖ := by linarith
  let e : Space N := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx_pos.ne']
  have heB : e ∈ closedUnitBall N := by
    simp only [closedUnitBall, Metric.mem_closedBall, dist_zero_right, he, le_refl]
  have hxe_le : ‖x - e‖ ≤ r0 := by
    have hxeq : x = ‖x‖ • e := by
      simp only [e, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    have hsub : x - e = (‖x‖ - 1) • e := by
      conv_lhs => lhs; rw [hxeq]
      conv_lhs => rhs; rw [← one_smul ℝ e]
      exact (sub_smul ‖x‖ (1 : ℝ) e).symm
    rw [hsub, norm_smul, Real.norm_eq_abs, he, mul_one,
      abs_of_nonpos (sub_nonpos.mpr hxn_le)]
    linarith
  let rho2 : Profile N := profileDensity p v2
  have hrho2_int : Integrable rho2 (lebesgue N) := profileDensity_integrable hp0.le h2C
  have hrho2_supp : ∀ y, y ∉ unitBall N → rho2 y = 0 := fun y hy =>
    indicator_of_notMem hy _
  have hrho2_bound : ∀ y, ‖rho2 y‖ ≤ M ^ p := by
    intro y
    by_cases hy : y ∈ unitBall N
    · have hyB : y ∈ closedUnitBall N := Metric.ball_subset_closedBall hy
      have hv2_pos : 0 < v2 y := zero_lt_one.trans_le (h2_ge y hyB)
      simp only [rho2, profileDensity, indicator_of_mem hy, absPow,
        abs_of_pos hv2_pos, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv2_pos p)]
      exact Real.rpow_le_rpow hv2_pos.le (hM2 y hyB) hp0.le
    · simp only [rho2, profileDensity, indicator_of_notMem hy, norm_zero, hMp.le]
  let rho_diff : Profile N := fun y => profileDensity p v1 y - profileDensity p v2 y
  have hrho_diff_int : Integrable rho_diff (lebesgue N) :=
    (profileDensity_integrable hp0.le h1C).sub hrho2_int
  have hrho_diff_supp : ∀ y, y ∉ unitBall N → rho_diff y = 0 := by
    intro y hy
    simp only [rho_diff, profileDensity, indicator_of_notMem hy, sub_self]
  let K1 : ℝ := p * M ^ p * (B - A)
  have hK1 : 0 ≤ K1 := mul_nonneg (mul_nonneg hp0.le hMp.le) hBA
  have hrho_diff_bound : ∀ y, ‖rho_diff y‖ ≤ K1 := by
    intro y
    by_cases hy : y ∈ unitBall N
    · have hyB : y ∈ closedUnitBall N := Metric.ball_subset_closedBall hy
      have hv1_pos : 0 < v1 y := zero_lt_one.trans_le (h1_ge y hyB)
      have hv2_pos : 0 < v2 y := zero_lt_one.trans_le (h2_ge y hyB)
      have hz_abs : |Real.log (v1 y) - Real.log (v2 y)| ≤ B - A := by
        have hlow := hA_low y hyB
        have hhigh := hB_high y hyB
        dsimp [profileLogRatio, v1, v2] at hlow hhigh
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      simp only [rho_diff, profileDensity, indicator_of_mem hy, absPow,
        abs_of_pos hv1_pos, abs_of_pos hv2_pos, Real.norm_eq_abs]
      calc
        |v1 y ^ p - v2 y ^ p| ≤ p * M ^ p * |Real.log (v1 y) - Real.log (v2 y)| :=
          abs_rpow_sub_le hp0 (h1_ge y hyB) (hM1 y hyB) (h2_ge y hyB) (hM2 y hyB)
        _ ≤ K1 := mul_le_mul_of_nonneg_left hz_abs (mul_nonneg hp0.le hMp.le)
    · simp only [rho_diff, profileDensity, indicator_of_notMem hy, sub_self, norm_zero, hK1]
  have hpot_diff : ∀ z : Space N,
      profileKernel N alpha p v1 z - profileKernel N alpha p v2 z =
        densityPotential N alpha rho_diff z := by
    intro z
    have hi1 := (profileKernel_row_and_continuous hN ha haN hp0.le h1C).1 z
    have hi2 := (profileKernel_row_and_continuous hN ha haN hp0.le h2C).1 z
    unfold profileKernel densityPotential
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall (fun y => (mul_sub _ _ _).symm))
  let a1 : ℝ := profileKernel N alpha p v1 x
  let a2 : ℝ := profileKernel N alpha p v2 x
  let b1 : ℝ := profileKernel N alpha p v1 e
  let b2 : ℝ := profileKernel N alpha p v2 e
  have ha1_ge : c0 ≤ a1 := profileKernel_lower hN ha haN hp0.le h1C h1_ge hx
  have ha2_ge : c0 ≤ a2 := profileKernel_lower hN ha haN hp0.le h2C h2_ge hx
  have hb1_ge : c0 ≤ b1 := profileKernel_lower hN ha haN hp0.le h1C h1_ge heB
  have hb2_ge : c0 ≤ b2 := profileKernel_lower hN ha haN hp0.le h2C h2_ge heB
  have ha1_pos : 0 < a1 := hc0.trans_le ha1_ge
  have ha2_pos : 0 < a2 := hc0.trans_le ha2_ge
  have hb1_pos : 0 < b1 := hc0.trans_le hb1_ge
  have hb2_pos : 0 < b2 := hc0.trans_le hb2_ge
  have hb2_up : |b2| ≤ M ^ p * C_up :=
    densityPotential_unitBall_bound hN ha haN hrho2_int hrho2_supp hMp.le hrho2_bound e
  have hb12_up : |b1 - b2| ≤ K1 * C_up := by
    rw [hpot_diff e]
    exact densityPotential_unitBall_bound hN ha haN hrho_diff_int hrho_diff_supp hK1
      hrho_diff_bound e
  have hdouble_osc : |(a1 - a2) - (b1 - b2)| ≤ ε * K1 := by
    rw [hpot_diff x, hpot_diff e]
    exact hosc rho_diff K1 hrho_diff_int hrho_diff_supp hK1 hrho_diff_bound hx heB hxe_le
  have ha2b2_osc : |b2 - a2| ≤ ε * M ^ p := by
    rw [abs_sub_comm]
    exact hosc rho2 (M ^ p) hrho2_int hrho2_supp hMp.le hrho2_bound hx heB hxe_le
  have hprod_ge1 : c0 ^ 2 ≤ a1 * b2 := by
    have h := mul_le_mul ha1_ge hb2_ge hc0.le ha1_pos.le
    simpa only [sq] using h
  have hprod_ge2 : c0 ^ 2 ≤ a2 * b1 := by
    have h := mul_le_mul ha2_ge hb1_ge hc0.le ha2_pos.le
    simpa only [sq] using h
  have hlog_id : kernelLogRatio N alpha p v1 v2 x - kernelLogRatio N alpha p v1 v2 e =
      Real.log (a1 * b2) - Real.log (a2 * b1) := by
    dsimp [kernelLogRatio, a1, a2, b1, b2]
    rw [Real.log_mul ha1_pos.ne' hb2_pos.ne', Real.log_mul ha2_pos.ne' hb1_pos.ne']
    ring
  have hprod_diff : |a1 * b2 - a2 * b1| ≤
      2 * C_up * p * (M ^ p) ^ 2 * ε * (B - A) := by
    have hid : a1 * b2 - a2 * b1 = b2 * ((a1 - a2) - (b1 - b2)) + (b1 - b2) * (b2 - a2) := by
      ring
    rw [hid]
    calc
      |b2 * ((a1 - a2) - (b1 - b2)) + (b1 - b2) * (b2 - a2)| ≤
          |b2 * ((a1 - a2) - (b1 - b2))| + |(b1 - b2) * (b2 - a2)| :=
        abs_add_le _ _
      _ = |b2| * |(a1 - a2) - (b1 - b2)| + |b1 - b2| * |b2 - a2| := by
        rw [abs_mul, abs_mul]
      _ ≤ (M ^ p * C_up) * (ε * K1) + (K1 * C_up) * (ε * M ^ p) := by
        exact add_le_add
          (mul_le_mul hb2_up hdouble_osc (abs_nonneg _) (mul_nonneg hMp.le hCup.le))
          (mul_le_mul hb12_up ha2b2_osc (abs_nonneg _) (mul_nonneg hK1 hCup.le))
      _ = 2 * C_up * p * (M ^ p) ^ 2 * ε * (B - A) := by
        dsimp [K1]
        ring
  have hker_upper :
      |kernelLogRatio N alpha p v1 v2 x - kernelLogRatio N alpha p v1 v2 e| ≤
        (p - 2) * ((B - A) / 4) := by
    rw [hlog_id]
    calc
      |Real.log (a1 * b2) - Real.log (a2 * b1)| ≤ |a1 * b2 - a2 * b1| / c0 ^ 2 :=
        abs_log_sub_le hc0_sq hprod_ge1 hprod_ge2
      _ ≤ (2 * C_up * p * (M ^ p) ^ 2 * ε * (B - A)) / c0 ^ 2 :=
        div_le_div_of_nonneg_right hprod_diff hc0_sq.le
      _ = D_const * ε * (B - A) := by
        dsimp [D_const]
        ring
      _ = (p - 2) * ((B - A) / 4) := by
        dsimp [ε]
        field_simp [hD_pos.ne']
  have hfloor : p - 2 ≤ logGrowthFloor p q := by
    unfold logGrowthFloor
    apply (le_div_iff₀ hp0).2
    nlinarith
  let L : ℝ := jumpValue p q
  have hL : 0 < L := jumpValue_pos hp2 hpq
  have hv1x_pos : 0 < v1 x := zero_lt_one.trans_le (h1_ge x hx)
  have hv2x_pos : 0 < v2 x := zero_lt_one.trans_le (h2_ge x hx)
  have hLv1 : L ≤ L * v1 x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (h1_ge x hx) hL.le
  have hLv2 : L ≤ L * v2 x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (h2_ge x hx) hL.le
  have hbranch_lower :
      (p - 2) * |profileLogRatio v1 v2 x| ≤
        |Real.log (boundaryNonlinearity p q (L * v1 x)) -
          Real.log (boundaryNonlinearity p q (L * v2 x))| := by
    rcases le_total (v2 x) (v1 x) with h21 | h12
    · have hlog_nn : 0 ≤ profileLogRatio v1 v2 x :=
        sub_nonneg.mpr (Real.log_le_log hv2x_pos h21)
      have hbg := branch_log_growth hp2 hpq hLv2 hLv1
        (mul_le_mul_of_nonneg_left h21 hL.le)
      rw [Real.log_mul hL.ne' hv1x_pos.ne', Real.log_mul hL.ne' hv2x_pos.ne'] at hbg
      have hbg' : logGrowthFloor p q * profileLogRatio v1 v2 x ≤
          Real.log (boundaryNonlinearity p q (L * v1 x)) -
            Real.log (boundaryNonlinearity p q (L * v2 x)) := by
        dsimp [profileLogRatio]
        linarith
      have hfloor_mul : (p - 2) * profileLogRatio v1 v2 x ≤
          logGrowthFloor p q * profileLogRatio v1 v2 x :=
        mul_le_mul_of_nonneg_right hfloor hlog_nn
      have hrhs_nn : 0 ≤ Real.log (boundaryNonlinearity p q (L * v1 x)) -
          Real.log (boundaryNonlinearity p q (L * v2 x)) :=
        (mul_nonneg (sub_nonneg.mpr hp2.le) hlog_nn).trans (hfloor_mul.trans hbg')
      rw [abs_of_nonneg hlog_nn, abs_of_nonneg hrhs_nn]
      exact hfloor_mul.trans hbg'
    · have hlog_nn : 0 ≤ profileLogRatio v2 v1 x :=
        sub_nonneg.mpr (Real.log_le_log hv1x_pos h12)
      have hbg := branch_log_growth hp2 hpq hLv1 hLv2
        (mul_le_mul_of_nonneg_left h12 hL.le)
      rw [Real.log_mul hL.ne' hv2x_pos.ne', Real.log_mul hL.ne' hv1x_pos.ne'] at hbg
      have hbg' : logGrowthFloor p q * profileLogRatio v2 v1 x ≤
          Real.log (boundaryNonlinearity p q (L * v2 x)) -
            Real.log (boundaryNonlinearity p q (L * v1 x)) := by
        dsimp [profileLogRatio]
        linarith
      have hfloor_mul : (p - 2) * profileLogRatio v2 v1 x ≤
          logGrowthFloor p q * profileLogRatio v2 v1 x :=
        mul_le_mul_of_nonneg_right hfloor hlog_nn
      have hrhs_nn : 0 ≤ Real.log (boundaryNonlinearity p q (L * v2 x)) -
          Real.log (boundaryNonlinearity p q (L * v1 x)) :=
        (mul_nonneg (sub_nonneg.mpr hp2.le) hlog_nn).trans (hfloor_mul.trans hbg')
      have hswap : |profileLogRatio v1 v2 x| = profileLogRatio v2 v1 x := by
        dsimp [profileLogRatio]
        rw [abs_sub_comm]
        exact abs_of_nonneg hlog_nn
      rw [hswap, abs_sub_comm, abs_of_nonneg hrhs_nn]
      exact hfloor_mul.trans hbg'
  have heq_diff := innerProfile_log_equation_difference (params := params)
    w1 w2 hu1 hu2 hp2 he hx
  change Real.log (boundaryNonlinearity p q (L * v1 x)) -
      Real.log (boundaryNonlinearity p q (L * v2 x)) =
    kernelLogRatio N alpha p v1 v2 x - kernelLogRatio N alpha p v1 v2 e at heq_diff
  have hcomb : (p - 2) * |profileLogRatio v1 v2 x| ≤ (p - 2) * ((B - A) / 4) := by
    rw [heq_diff] at hbranch_lower
    exact hbranch_lower.trans hker_upper
  exact le_of_mul_le_mul_left hcomb (sub_pos.mpr hp2)

end TfcTf018
