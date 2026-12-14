import Conjectures.Tfc.Tf049

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TF049
open scoped ENNReal

noncomputable section
namespace TF054

/-! ### Part 0: Basic kernel, measure, and density helpers -/

private lemma mass_eq_kernelMassFactor (N : ℕ) (α : ℝ) :
    TF046M.mass N α = kernelMassFactor N α := by
  unfold TF046M.mass kernelMassFactor
  rw [add_comm (α / 2) 1]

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

/-! ### Part 1: Quantitative O(alpha) Cval rate and L2 mass convergence -/

private lemma ball_real_of_pos (N : ℕ) {R : ℝ} (hR : 0 < R) :
    (lebesgue N).real (Metric.ball (0 : Space N) R) = R ^ N * unitVolume N := by
  let _ : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hR
  simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _), unitVolume] using congrArg ENNReal.toReal h

private lemma ballIndicator_integral (N : ℕ) (R : ℝ) :
    (∫ x, TfcTf000.ballIndicator N R x ∂lebesgue N) =
      (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  unfold TfcTf000.ballIndicator
  rw [integral_indicator_const (1 : ℝ) measurableSet_ball, smul_eq_mul, mul_one]

private lemma ballIndicator_translation_layer {N : ℕ} {R : ℝ}
    (z x : Space N) :
    |TfcTf000.ballIndicator N R x - TfcTf000.ballIndicator N R (x - z)| ^ 2 ≤
      TfcTf000.ballIndicator N (R + ‖z‖) x - TfcTf000.ballIndicator N (R - ‖z‖) x := by
  have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - z) z
  by_cases hin : ‖x‖ < R - ‖z‖
  · have hx : x ∈ Metric.ball (0 : Space N) R := by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith [norm_nonneg z]
    have hshift : x - z ∈ Metric.ball (0 : Space N) R := by
      simp only [Metric.mem_ball, dist_zero_right]
      exact (norm_sub_le x z).trans_lt (by linarith)
    have hinner : x ∈ Metric.ball (0 : Space N) (R - ‖z‖) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hin
    have houter : x ∈ Metric.ball (0 : Space N) (R + ‖z‖) := by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith [norm_nonneg z]
    simp only [TfcTf000.ballIndicator, indicator_of_mem hx, indicator_of_mem hshift,
      indicator_of_mem hinner, indicator_of_mem houter]
    norm_num
  · have hinner : x ∉ Metric.ball (0 : Space N) (R - ‖z‖) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hin
    by_cases hout : ‖x‖ < R + ‖z‖
    · have houter : x ∈ Metric.ball (0 : Space N) (R + ‖z‖) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hout
      by_cases hx : x ∈ Metric.ball (0 : Space N) R <;>
        by_cases hshift : x - z ∈ Metric.ball (0 : Space N) R <;>
        simp [TfcTf000.ballIndicator, indicator_of_mem, indicator_of_notMem, hx, hshift,
          houter, hinner]
    · have hx : x ∉ Metric.ball (0 : Space N) R := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith [norm_nonneg z]
      have hshift : x - z ∉ Metric.ball (0 : Space N) R := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      have houter : x ∉ Metric.ball (0 : Space N) (R + ‖z‖) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hout
      simp only [TfcTf000.ballIndicator, indicator_of_notMem hx, indicator_of_notMem hshift,
        indicator_of_notMem hinner, indicator_of_notMem houter]
      norm_num

private lemma ballIndicator_translation_volume_bound {N : ℕ} {R : ℝ}
    (z : Space N) :
    translationError (TfcTf000.ballIndicator N R) z ≤
      (lebesgue N).real (Metric.ball (0 : Space N) (R + ‖z‖)) -
        (lebesgue N).real (Metric.ball (0 : Space N) (R - ‖z‖)) := by
  have hf := TfcTf000.ballIndicator_memLp N 2 R
  have hI : Integrable
      (fun x => |TfcTf000.ballIndicator N R x - TfcTf000.ballIndicator N R (x - z)| ^ 2)
      (lebesgue N) := by
    have h := (hf.sub (memLp_translate hf z)).integrable_norm_pow (p := 2) (by decide)
    have h' : Integrable
        (fun x => |TfcTf000.ballIndicator N R x -
          TfcTf000.translate z (TfcTf000.ballIndicator N R) x| ^ 2) (lebesgue N) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using h
    exact h'
  have houter : Integrable (TfcTf000.ballIndicator N (R + ‖z‖)) (lebesgue N) :=
    memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 _)
  have hinner : Integrable (TfcTf000.ballIndicator N (R - ‖z‖)) (lebesgue N) :=
    memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 _)
  have hmajor : Integrable (fun x =>
      TfcTf000.ballIndicator N (R + ‖z‖) x - TfcTf000.ballIndicator N (R - ‖z‖) x) (lebesgue N) :=
    (houter.sub hinner).congr (Eventually.of_forall fun _ => rfl)
  have hle := integral_mono_ae hI hmajor
    (Eventually.of_forall fun x => ballIndicator_translation_layer z x)
  rw [integral_sub houter hinner, ballIndicator_integral, ballIndicator_integral] at hle
  exact hle

private lemma symmetric_radius_power_bound (N : ℕ) {R s : ℝ}
    (hR : 0 < R) (hs : 0 ≤ s) (hsmall : s ≤ R / 2) :
    (R + s) ^ N - (R - s) ^ N ≤ 2 * (N : ℝ) * (2 * R) ^ (N - 1) * s := by
  have ha : 0 ≤ R + s := by linarith
  have hb : 0 ≤ R - s := by linarith
  have hmax : max |R + s| |R - s| ≤ 2 * R := by
    rw [abs_of_nonneg ha, abs_of_nonneg hb]
    exact max_le (by linarith) (by linarith)
  have hpow : max |R + s| |R - s| ^ (N - 1) ≤ (2 * R) ^ (N - 1) :=
    pow_le_pow_left₀ ((abs_nonneg (R + s)).trans (le_max_left _ _)) hmax _
  have habs : |(R + s) - (R - s)| = 2 * s := by
    rw [show (R + s) - (R - s) = 2 * s by ring, abs_of_nonneg (by linarith)]
  calc
    (R + s) ^ N - (R - s) ^ N ≤ |(R + s) ^ N - (R - s) ^ N| := le_abs_self _
    _ ≤ |(R + s) - (R - s)| * (N : ℝ) * max |R + s| |R - s| ^ (N - 1) :=
      abs_pow_sub_pow_le (R + s) (R - s) N
    _ ≤ (2 * s) * (N : ℝ) * (2 * R) ^ (N - 1) := by
      rw [habs]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2 * (N : ℝ) * (2 * R) ^ (N - 1) * s := by ring

private def ballLayerConst (N : ℕ) : ℝ :=
  2 * (N : ℝ) * (2 * unitRadius N) ^ (N - 1) * unitVolume N + 8 / unitRadius N

private lemma ballLayerConst_pos (N : ℕ) : 0 < ballLayerConst N := by
  unfold ballLayerConst
  have hR := unitRadius_pos N
  have hV := unitVolume_pos N
  positivity

private lemma ballTrial_translationError_linear {N : ℕ} (hN : 2 ≤ N) (z : Space N) :
    translationError (ballTrial N) z ≤ ballLayerConst N * ‖z‖ := by
  have hN1 : 1 ≤ N := by omega
  let R := unitRadius N
  have hR : 0 < R := unitRadius_pos N
  have hV := unitVolume_pos N
  have hcoef : 0 ≤ 2 * (N : ℝ) * (2 * R) ^ (N - 1) * unitVolume N := by positivity
  by_cases hs : ‖z‖ ≤ R / 2
  · have hinner : 0 < R - ‖z‖ := by linarith
    have houter : 0 < R + ‖z‖ := by positivity
    have hv := ballIndicator_translation_volume_bound (R := R) z
    rw [ball_real_of_pos N houter, ball_real_of_pos N hinner] at hv
    have hp := mul_le_mul_of_nonneg_right
      (symmetric_radius_power_bound N hR (norm_nonneg z) hs) hV.le
    have hsmall : translationError (ballTrial N) z ≤
        (2 * (N : ℝ) * (2 * R) ^ (N - 1) * unitVolume N) * ‖z‖ := by
      change translationError (TfcTf000.ballIndicator N R) z ≤ _
      calc
        translationError (TfcTf000.ballIndicator N R) z
          ≤ (R + ‖z‖) ^ N * unitVolume N - (R - ‖z‖) ^ N * unitVolume N := hv
        _ = ((R + ‖z‖) ^ N - (R - ‖z‖) ^ N) * unitVolume N := by ring
        _ ≤ (2 * (N : ℝ) * (2 * R) ^ (N - 1) * ‖z‖) * unitVolume N := hp
        _ = (2 * (N : ℝ) * (2 * R) ^ (N - 1) * unitVolume N) * ‖z‖ := by ring
    exact hsmall.trans (mul_le_mul_of_nonneg_right (by
      change _ ≤ _ + 8 / R
      exact le_add_of_nonneg_right (div_nonneg (by norm_num) hR.le)) (norm_nonneg z))
  · have hcorr := correlation_abs_le (ballTrial_memLp N 2) z
    rw [ballTrial_massL2 hN1] at hcorr
    have hfour : translationError (ballTrial N) z ≤ 4 := by
      rw [translationError_eq (ballTrial_memLp N 2), ballTrial_massL2 hN1]
      linarith [neg_le_of_abs_le hcorr]
    have hlarge : 4 ≤ (8 / R) * ‖z‖ := by
      have hs' : R / 2 < ‖z‖ := lt_of_not_ge hs
      have hquot : 4 ≤ (8 * ‖z‖) / R := (le_div_iff₀ hR).2 (by linarith)
      convert hquot using 1; ring
    exact hfour.trans (hlarge.trans (mul_le_mul_of_nonneg_right (by
      change 8 / R ≤ _ + 8 / R
      exact le_add_of_nonneg_left hcoef) (norm_nonneg z)))

private lemma ballTrial_interaction_lower_linear {N : ℕ} {p q α : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hq : 2 * p ≤ q)
    (hα : 0 < α) (hαw : α ≤ alphaZeroWindow N p) :
    kernelMassFactor N α - (ballLayerConst N / 2) * (α * TF046M.mass N α / (α + 1)) ≤
      interaction (zeroParameters N p q α) (ballTrial N) := by
  have hN1 : 1 ≤ N := by omega
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hparams : Parameters.IsAdmissible ⟨N, α, p, q⟩ :=
    zeroParameters_isAdmissible hN1 hp hq hα hαw
  have hαN : α < (N : ℝ) := hparams.alpha_lt_N
  have hcorr_eq : interaction (zeroParameters N p q α) (ballTrial N) =
      ∫ z, rieszKernel N α z * correlation (ballTrial N) z ∂lebesgue N := by
    have h := interaction_eq_correlation (params := ⟨N, α, p, q⟩) hparams
      (ballTrial_admissible ⟨N, α, p, q⟩)
    rw [ballTrial_absPow hp0] at h
    exact h
  have hint_full : Integrable (fun z => rieszKernel N α z * correlation (ballTrial N) z)
      (lebesgue N) := by
    have h := original_weighted_correlation_integrable (params := ⟨N, α, p, q⟩) hparams
      (ballTrial_admissible ⟨N, α, p, q⟩)
    rw [ballTrial_absPow hp0] at h
    exact h
  have hnear_int : Integrable (rieszNearKernel N α) (lebesgue N) :=
    rieszNear_integrable hN1 hα hαN
  have hpow_int : Integrable (TF046M.powCut N (α + 1) (Iio 1)) (lebesgue N) :=
    powCut_near_integrable hN (by linarith : 0 < α + 1)
  let L : ℝ := ballLayerConst N
  let g : Space N → ℝ := fun z =>
    rieszNearKernel N α z - (L / 2) * (TF046M.coeff N α * TF046M.powCut N (α + 1) (Iio 1) z)
  have hg_int : Integrable g (lebesgue N) :=
    hnear_int.sub ((hpow_int.const_mul (TF046M.coeff N α)).const_mul (L / 2))
  have hpt : ∀ z : Space N, g z ≤ rieszKernel N α z * correlation (ballTrial N) z := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · have hz_lt : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
      have hnear_eq : rieszNearKernel N α z = rieszKernel N α z := by
        simp only [rieszNearKernel, Set.indicator_of_mem hz]
      have hprod_eq : rieszKernel N α z * ‖z‖ =
          TF046M.coeff N α * TF046M.powCut N (α + 1) (Iio 1) z := by
        by_cases hz0 : z = 0
        · simp [hz0, rieszKernel_zero, TF046M.powCut]
        · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          rw [rieszKernel_eq_of_ne_zero N α hz0]
          unfold TF046M.powCut
          simp only [hz0, ite_false, Set.indicator_of_mem (show ‖z‖ ∈ Iio (1 : ℝ) from hz_lt)]
          change rieszConstant N α * ‖z‖ ^ (α - (N : ℝ)) * ‖z‖ =
            rieszConstant N α * ‖z‖ ^ (α + 1 - (N : ℝ))
          rw [mul_assoc]
          congr 1
          calc
            ‖z‖ ^ (α - (N : ℝ)) * ‖z‖ = ‖z‖ ^ (α - (N : ℝ)) * ‖z‖ ^ (1 : ℝ) := by
              rw [Real.rpow_one]
            _ = ‖z‖ ^ ((α - (N : ℝ)) + 1) := (Real.rpow_add hzn _ _).symm
            _ = ‖z‖ ^ (α + 1 - (N : ℝ)) := by congr 1; ring
      have hcorr_id : correlation (ballTrial N) z = 1 - translationError (ballTrial N) z / 2 := by
        rw [correlation_eq_error (ballTrial_memLp N 2) z, ballTrial_massL2 hN1]
      have herr_le : translationError (ballTrial N) z ≤ L * ‖z‖ :=
        ballTrial_translationError_linear hN z
      have hK_nn : 0 ≤ rieszKernel N α z := rieszKernel_nonneg hα hαN z
      dsimp only [g]
      rw [hnear_eq, ← hprod_eq, hcorr_id]
      have hmul : rieszKernel N α z * (translationError (ballTrial N) z / 2) ≤
          rieszKernel N α z * (L * ‖z‖ / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right herr_le (by norm_num)) hK_nn
      linarith only [hmul]
    · have hz_not : ‖z‖ ∉ Iio (1 : ℝ) := by
        simpa only [Metric.mem_ball, dist_zero_right, mem_Iio] using hz
      have hnear_eq : rieszNearKernel N α z = 0 := by
        simp only [rieszNearKernel, Set.indicator_of_notMem hz]
      have hpow_eq : TF046M.powCut N (α + 1) (Iio 1) z = 0 := by
        unfold TF046M.powCut
        split
        · rfl
        · exact Set.indicator_of_notMem hz_not _
      dsimp only [g]
      rw [hnear_eq, hpow_eq, mul_zero, mul_zero, sub_zero]
      exact mul_nonneg (rieszKernel_nonneg hα hαN z)
        (correlation_nonneg (ballTrial_nonnegativeAE N) z)
  have hint_le : (∫ z, g z ∂lebesgue N) ≤
      ∫ z, rieszKernel N α z * correlation (ballTrial N) z ∂lebesgue N :=
    integral_mono hg_int hint_full hpt
  have hg_eval : (∫ z, g z ∂lebesgue N) =
      kernelMassFactor N α - (L / 2) * (α * TF046M.mass N α / (α + 1)) := by
    dsimp only [g]
    rw [integral_sub hnear_int ((hpow_int.const_mul (TF046M.coeff N α)).const_mul (L / 2)),
      integral_const_mul, integral_const_mul, rieszNear_integral hN1 hα hαN]
    have hcut : (∫ z, TF046M.powCut N (α + 1) (Iio 1) z ∂lebesgue N) = TF046M.area N / (α + 1) :=
      TF046M.cut_near hN (by linarith : 0 < α + 1)
    rw [hcut]
    have hac := TF046M.area_coeff hN hα
    have hrew : TF046M.coeff N α * (TF046M.area N / (α + 1)) =
        α * TF046M.mass N α / (α + 1) := by
      rw [← mul_div_assoc, hac]
    rw [hrew]
  rw [hcorr_eq, ← hg_eval]
  exact hint_le

private lemma sequence_Cval_and_L2 {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u : ℕ → TF049.X N → ℝ}
    (hα_pos : ∀ k, 0 < α k)
    (hα_bd : ∀ k, α k < TF049.bound N p)
    (hα_tend : Tendsto α atTop (𝓝 0))
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (hu : ∀ k, TF049.actual N (α k) p (q k) (u k)) :
    (∃ K_C : ℝ, 0 < K_C ∧ ∀ᶠ k in atTop,
      |TF049.Cval N (α k) p (q k) (u k) - 1| ≤ K_C * α k) ∧
    Tendsto (fun k => ∫ x : TF049.X N, (TF046Ann.ρ p (q k) (u k) x) ^ 2) atTop (𝓝 1) := by
  have hN1 : 1 ≤ N := by omega
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq_gt : ∀ k, 2 * p < q k := fun k => (lt_div_iff₀ hp0).mp (by linarith [hδ_pos k])
  have hα_within : Tendsto α atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within α hα_tend (.of_forall hα_pos)
  -- First-order O(alpha) bounds on kernelMassFactor and rieszConstant
  have hkm_tend : Tendsto (fun k => kernelMassFactor N (α k)) atTop (𝓝 1) :=
    (kernelMassFactor_tendsto_zero hN1).comp hα_tend
  have hkm_diff : Tendsto (fun k => (kernelMassFactor N (α k) - 1) / α k) atTop
      (𝓝 (firstCoefficient N)) :=
    (kernelMassFactor_first_order hN1).comp hα_within
  have hrc_div : Tendsto (fun k => rieszConstant N (α k) / α k) atTop
      (𝓝 (1 / sphereCoefficient N)) :=
    (rieszConstant_div_alpha_tendsto hN1).comp hα_within
  let C_km : ℝ := |firstCoefficient N| + 1
  have hC_km : 0 < C_km := by unfold C_km; positivity
  let C_rc : ℝ := 1 / sphereCoefficient N + 1
  have hC_rc : 0 < C_rc := by
    unfold C_rc
    have := sphereCoefficient_pos hN1
    positivity
  have hfar_nn : 0 ≤ farCost N p (alphaZeroWindow N p) := by
    unfold farCost
    simp only [hp2, ite_true]
    exact Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
  let F_c : ℝ := farCost N p (alphaZeroWindow N p)
  let K_hi : ℝ := C_km + C_rc * F_c
  let K_lo : ℝ := C_km + ballLayerConst N
  let K_C : ℝ := max K_hi K_lo
  have hK_C : 0 < K_C := lt_of_lt_of_le (by unfold K_lo; linarith [ballLayerConst_pos N])
    (le_max_right K_hi K_lo)
  have hev_km_rate : ∀ᶠ k in atTop, |kernelMassFactor N (α k) - 1| ≤ C_km * α k := by
    filter_upwards [Metric.tendsto_nhds.mp hkm_diff 1 zero_lt_one] with k hk
    rw [Real.dist_eq] at hk
    have hquot_le : |(kernelMassFactor N (α k) - 1) / α k| ≤ C_km := by
      have htri : |(kernelMassFactor N (α k) - 1) / α k| ≤
          |(kernelMassFactor N (α k) - 1) / α k - firstCoefficient N| + |firstCoefficient N| := by
        simpa only [sub_add_cancel] using
          abs_add_le ((kernelMassFactor N (α k) - 1) / α k - firstCoefficient N) (firstCoefficient N)
      unfold C_km
      linarith only [htri, hk]
    rw [abs_div, abs_of_pos (hα_pos k), div_le_iff₀ (hα_pos k)] at hquot_le
    exact hquot_le
  have hev_km_pos : ∀ᶠ k in atTop, (1 / 2 : ℝ) < kernelMassFactor N (α k) :=
    hkm_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_km_le2 : ∀ᶠ k in atTop, kernelMassFactor N (α k) < 2 :=
    hkm_tend.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hev_rc_rate : ∀ᶠ k in atTop, rieszConstant N (α k) ≤ C_rc * α k := by
    filter_upwards [Metric.tendsto_nhds.mp hrc_div 1 zero_lt_one] with k hk
    rw [Real.dist_eq] at hk
    have hle : rieszConstant N (α k) / α k ≤ C_rc := by
      unfold C_rc
      linarith only [(abs_lt.mp hk).2]
    exact (div_le_iff₀ (hα_pos k)).mp hle
  have hev_w : ∀ᶠ k in atTop, α k ≤ alphaZeroWindow N p :=
    (hα_tend.eventually (gt_mem_nhds (alphaZeroWindow_pos hN1 hp))).mono fun _ h => h.le
  have hC_ev : ∀ᶠ k in atTop, |TF049.Cval N (α k) p (q k) (u k) - 1| ≤ K_C * α k := by
    filter_upwards [hev_km_rate, hev_km_pos, hev_km_le2, hev_rc_rate, hev_w] with
      k hkm_r hkm_p hkm_2 hrc_r hαw
    have hg : IsGroundState (zeroParameters N p (q k) (α k)) (u k) :=
      (TF049.targetGround_iff_isGroundState hN hp (hq_gt k) (hα_pos k) (hα_bd k) (u k)).mp (hu k).1
    have hL2_le : (∫ x : TF049.X N, (TF046Ann.ρ p (q k) (u k) x) ^ 2) ≤ 1 :=
      actual_rho_massL2_le_one hN hp hp2 (hq_gt k) (hα_pos k) (hα_bd k) (hu k)
    have hC_up : TF049.Cval N (α k) p (q k) (u k) ≤
        kernelMassFactor N (α k) * (∫ x : TF049.X N, (TF046Ann.ρ p (q k) (u k) x) ^ 2) +
          rieszConstant N (α k) * F_c := by
      rw [TF049.actual_Cval_eq_interaction hN hp hp2 (hq_gt k) (hu k),
        ← actual_rho_massL2_eq_integral hN hp hp2 (hq_gt k) (hu k),
        ← actual_absPow_normalizedProfile_eq_rho hN hp hp2 (hq_gt k) (hu k)]
      exact ground_normalized_interaction_upper hg (hq_gt k).le hαw
    have hC_hi : TF049.Cval N (α k) p (q k) (u k) ≤ 1 + K_hi * α k := by
      have h1 : kernelMassFactor N (α k) * (∫ x : TF049.X N, (TF046Ann.ρ p (q k) (u k) x) ^ 2) ≤
          kernelMassFactor N (α k) * 1 :=
        mul_le_mul_of_nonneg_left hL2_le (by linarith only [hkm_p])
      have h2 : rieszConstant N (α k) * F_c ≤ (C_rc * α k) * F_c :=
        mul_le_mul_of_nonneg_right hrc_r hfar_nn
      have h3 := (abs_le.mp hkm_r).2
      unfold K_hi
      linarith only [hC_up, h1, h2, h3]
    have hC_ball : interaction (zeroParameters N p (q k) (α k)) (ballTrial N) ≤
        TF049.Cval N (α k) p (q k) (u k) := by
      rw [TF049.actual_Cval_eq_interaction hN hp hp2 (hq_gt k) (hu k)]
      exact ground_normalized_ball_comparison hg
    have hball_lo := ballTrial_interaction_lower_linear hN hp (hq_gt k).le (hα_pos k) hαw
    have hmass_ratio : α k * TF046M.mass N (α k) / (α k + 1) ≤ 2 * α k := by
      rw [mass_eq_kernelMassFactor N (α k)]
      have hden : (1 : ℝ) ≤ α k + 1 := by linarith [hα_pos k]
      have hnum : α k * kernelMassFactor N (α k) ≤ 2 * α k := by
        nlinarith only [hα_pos k, hkm_2]
      calc
        α k * kernelMassFactor N (α k) / (α k + 1)
          ≤ α k * kernelMassFactor N (α k) / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg (hα_pos k).le (by linarith only [hkm_p]))
              zero_lt_one hden
        _ = α k * kernelMassFactor N (α k) := div_one _
        _ ≤ 2 * α k := hnum
    have hC_lo : 1 - K_lo * α k ≤ TF049.Cval N (α k) p (q k) (u k) := by
      have h1 : (ballLayerConst N / 2) * (α k * TF046M.mass N (α k) / (α k + 1)) ≤
          ballLayerConst N * α k := by
        have hpos_L := ballLayerConst_pos N
        have := mul_le_mul_of_nonneg_left hmass_ratio (show 0 ≤ ballLayerConst N / 2 by positivity)
        linarith only [this]
      have h2 := (abs_le.mp hkm_r).1
      unfold K_lo
      linarith only [hC_ball, hball_lo, h1, h2]
    have hKhi_le : K_hi * α k ≤ K_C * α k :=
      mul_le_mul_of_nonneg_right (le_max_left K_hi K_lo) (hα_pos k).le
    have hKlo_le : K_lo * α k ≤ K_C * α k :=
      mul_le_mul_of_nonneg_right (le_max_right K_hi K_lo) (hα_pos k).le
    exact abs_le.mpr ⟨by linarith only [hC_lo, hKlo_le], by linarith only [hC_hi, hKhi_le]⟩
  have hL2_tend : Tendsto (fun k => ∫ x : TF049.X N, (TF046Ann.ρ p (q k) (u k) x) ^ 2)
      atTop (𝓝 1) := by
    let loFn : ℕ → ℝ := fun k => (1 - (K_C + C_rc * F_c) * α k) / kernelMassFactor N (α k)
    have hlo_tend : Tendsto loFn atTop (𝓝 1) := by
      have hnum : Tendsto (fun k => 1 - (K_C + C_rc * F_c) * α k) atTop (𝓝 1) := by
        simpa only [mul_zero, sub_zero] using
          tendsto_const_nhds.sub (hα_tend.const_mul (K_C + C_rc * F_c))
      have hdiv := hnum.div hkm_tend one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds ?_ ?_
    · filter_upwards [hC_ev, hev_km_pos, hev_rc_rate, hev_w] with k hCk hkm_p hrc_r hαw
      have hg : IsGroundState (zeroParameters N p (q k) (α k)) (u k) :=
        (TF049.targetGround_iff_isGroundState hN hp (hq_gt k) (hα_pos k) (hα_bd k) (u k)).mp (hu k).1
      have hC_up : TF049.Cval N (α k) p (q k) (u k) ≤
          kernelMassFactor N (α k) * (∫ x : TF049.X N, (TF046Ann.ρ p (q k) (u k) x) ^ 2) +
            rieszConstant N (α k) * F_c := by
        rw [TF049.actual_Cval_eq_interaction hN hp hp2 (hq_gt k) (hu k),
          ← actual_rho_massL2_eq_integral hN hp hp2 (hq_gt k) (hu k),
          ← actual_absPow_normalizedProfile_eq_rho hN hp hp2 (hq_gt k) (hu k)]
        exact ground_normalized_interaction_upper hg (hq_gt k).le hαw
      have hrc_F : rieszConstant N (α k) * F_c ≤ (C_rc * α k) * F_c :=
        mul_le_mul_of_nonneg_right hrc_r hfar_nn
      have hC_ge : 1 - K_C * α k ≤ TF049.Cval N (α k) p (q k) (u k) := by
        linarith only [(abs_le.mp hCk).1]
      dsimp only [loFn]
      rw [div_le_iff₀ (by linarith only [hkm_p] : 0 < kernelMassFactor N (α k))]
      linarith only [hC_ge, hC_up, hrc_F]
    · exact .of_forall fun k =>
        actual_rho_massL2_le_one hN hp hp2 (hq_gt k) (hα_pos k) (hα_bd k) (hu k)
  exact ⟨⟨K_C, hK_C, hC_ev⟩, hL2_tend⟩

/-! ### Part 2: Peak convergence and peak g bound in the large-t regime -/

private lemma slope_identity {N : ℕ} {p q α : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hq : 2 * p < q) :
    TF046Ann.θ N p q α * (2 / p - 2) + (1 - TF046Ann.θ N p q α) * (q / p - 2) =
      ((2 - 2 / p) * (q / p - 2) - (2 / p) * (q / p) * (α / (N : ℝ))) / 2 := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq2 : 0 < q - 2 := by linarith
  unfold TF046Ann.θ
  field_simp [hNpos.ne', hp0.ne', hq2.ne']
  ring

private lemma sequence_peak_tendsto_and_g_bound {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u : ℕ → TF049.X N → ℝ}
    (hα_pos : ∀ k, 0 < α k)
    (hα_bd : ∀ k, α k < TF049.bound N p)
    (hα_tend : Tendsto α atTop (𝓝 0))
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (hδ_tend : Tendsto (fun k => q k / p - 2) atTop (𝓝 0))
    (ht_tend : Tendsto (fun k => (q k / p - 2) / α k) atTop atTop)
    (hu : ∀ k, TF049.actual N (α k) p (q k) (u k))
    {K_C : ℝ} (hK_C : 0 < K_C)
    (hC_rate : ∀ᶠ k in atTop, |TF049.Cval N (α k) p (q k) (u k) - 1| ≤ K_C * α k) :
    Tendsto (fun k => TF046Ann.ρ p (q k) (u k) 0) atTop (𝓝 1) ∧
    (∃ K_g : ℝ, 0 < K_g ∧ ∀ᶠ k in atTop,
      TF046Ann.θ N p (q k) (α k) * (TF046Ann.ρ p (q k) (u k) 0) ^ (2 / p - 1) +
        (1 - TF046Ann.θ N p (q k) (α k)) * (TF046Ann.ρ p (q k) (u k) 0) ^ (q k / p - 1) ≤ K_g) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq_gt : ∀ k, 2 * p < q k := fun k => (lt_div_iff₀ hp0).mp (by linarith [hδ_pos k])
  let m : ℝ := 2 / p
  let β : ℝ := 2 - m
  have hm0 : 0 < m := div_pos two_pos hp0
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hβ : 0 < β := sub_pos.mpr hm2
  let d : ℝ := (N : ℝ) / m
  have hd : 0 < d := div_pos hNpos hm0
  let B : ℝ := TF046P.envelope N m
  have hB_nn : 0 ≤ B := by unfold B TF046P.envelope; positivity
  have hα_within : Tendsto α atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within α hα_tend (.of_forall hα_pos)
  have hkm_tend : Tendsto (fun k => kernelMassFactor N (α k)) atTop (𝓝 1) :=
    (kernelMassFactor_tendsto_zero hN1).comp hα_tend
  have hkm_diff : Tendsto (fun k => (kernelMassFactor N (α k) - 1) / α k) atTop
      (𝓝 (firstCoefficient N)) :=
    (kernelMassFactor_first_order hN1).comp hα_within
  let C_km : ℝ := |firstCoefficient N| + 1
  have hC_km : 0 < C_km := by unfold C_km; positivity
  let C_nc : ℝ := C_km + 4 * B / d
  have hC_nc : 0 < C_nc := by unfold C_nc; positivity
  have hev_km_rate : ∀ᶠ k in atTop, |kernelMassFactor N (α k) - 1| ≤ C_km * α k := by
    filter_upwards [Metric.tendsto_nhds.mp hkm_diff 1 zero_lt_one] with k hk
    rw [Real.dist_eq] at hk
    have htri : |(kernelMassFactor N (α k) - 1) / α k| ≤
        |(kernelMassFactor N (α k) - 1) / α k - firstCoefficient N| + |firstCoefficient N| := by
      simpa only [sub_add_cancel] using
        abs_add_le ((kernelMassFactor N (α k) - 1) / α k - firstCoefficient N) (firstCoefficient N)
    have hle : |(kernelMassFactor N (α k) - 1) / α k| ≤ C_km := by
      unfold C_km; linarith only [htri, hk]
    rwa [abs_div, abs_of_pos (hα_pos k), div_le_iff₀ (hα_pos k)] at hle
  have hev_km_le2 : ∀ᶠ k in atTop, kernelMassFactor N (α k) ≤ 2 :=
    (hkm_tend.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h => h.le
  have hev_km_pos : ∀ᶠ k in atTop, 0 < kernelMassFactor N (α k) :=
    hkm_tend.eventually (lt_mem_nhds zero_lt_one)
  have hev_α_d : ∀ᶠ k in atTop, α k ≤ d / 2 :=
    (hα_tend.eventually (gt_mem_nhds (half_pos hd))).mono fun _ h => h.le
  have hev_nc_rate : ∀ᶠ k in atTop, TF046M.nearCost N d 1 B (α k) ≤ 1 + C_nc * α k := by
    filter_upwards [hev_km_rate, hev_km_le2, hev_km_pos, hev_α_d] with k hkm_r hkm_2 hkm_p hαd
    unfold TF046M.nearCost
    rw [mass_eq_kernelMassFactor N (α k)]
    have hden_ge : d / 2 ≤ d - α k := by linarith only [hαd]
    have hfrac : α k / (d - α k) ≤ 2 / d * α k := by
      have h1 : α k / (d - α k) ≤ α k / (d / 2) :=
        div_le_div_of_nonneg_left (hα_pos k).le (half_pos hd) hden_ge
      have h2 : α k / (d / 2) = 2 / d * α k := by field_simp [hd.ne']
      linarith only [h1, h2]
    have hterm : kernelMassFactor N (α k) * (B * (α k / (d - α k))) ≤ (4 * B / d) * α k := by
      have h1 : B * (α k / (d - α k)) ≤ B * (2 / d * α k) :=
        mul_le_mul_of_nonneg_left hfrac hB_nn
      have h2 : kernelMassFactor N (α k) * (B * (α k / (d - α k))) ≤
          2 * (B * (2 / d * α k)) :=
        mul_le_mul hkm_2 h1 (mul_nonneg hB_nn (div_nonneg (hα_pos k).le (by linarith only [hαd, hd])))
          (by norm_num)
      have h3 : 2 * (B * (2 / d * α k)) = (4 * B / d) * α k := by ring
      linarith only [h2, h3]
    have hkm_hi : kernelMassFactor N (α k) ≤ 1 + C_km * α k := by
      linarith only [(abs_le.mp hkm_r).2]
    unfold C_nc
    linarith only [hkm_hi, hterm]
  have hev_C_half : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ TF049.Cval N (α k) p (q k) (u k) := by
    filter_upwards [hC_rate, hα_tend.eventually (gt_mem_nhds (show 0 < 1 / (2 * K_C) by positivity))]
      with k hCk hαk
    have h1 : K_C * α k < 1 / 2 := by
      have := mul_lt_mul_of_pos_left hαk hK_C
      have hrew : K_C * (1 / (2 * K_C)) = 1 / 2 := by field_simp [hK_C.ne']
      linarith only [this, hrew]
    linarith only [(abs_le.mp hCk).1, h1]
  have hev_δ_le1 : ∀ᶠ k in atTop, q k / p - 2 ≤ 1 :=
    (hδ_tend.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  have hev_t_big : ∀ᶠ k in atTop, 6 * m / ((N : ℝ) * β) ≤ (q k / p - 2) / α k :=
    ht_tend.eventually (eventually_ge_atTop (6 * m / ((N : ℝ) * β)))
  have hH_ge1 : ∀ k, 1 ≤ TF046Ann.ρ p (q k) (u k) 0 := by
    intro k
    have hm_lt_n : 2 / p < q k / p := hm2.trans (by linarith [hδ_pos k])
    have hnorm := TF049.actual_scale_length_pos hN hp hp2 (hq_gt k) (hu k)
    exact TF046P.one_le_peak hm_lt_n (TF049.actual_rho_pos hN hp hp2 (hq_gt k) (hu k))
      (fun x y hxy => TF049.actual_rho_mono hN hp hp2 (hq_gt k) (hu k) hxy)
      hnorm.2.2.1 hnorm.2.2.2
  let K_peak : ℝ := 8 * (C_nc + K_C) / β
  have hK_peak : 0 < K_peak := by unfold K_peak; positivity
  let capSeq : ℕ → ℝ := fun k => Real.exp (K_peak / ((q k / p - 2) / α k))
  have hcap_tend : Tendsto capSeq atTop (𝓝 1) := by
    have hdiv : Tendsto (fun k => K_peak / ((q k / p - 2) / α k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht_tend
    simpa only [Real.exp_zero] using hdiv.rexp
  have hpeak : Tendsto (fun k => TF046Ann.ρ p (q k) (u k) 0) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcap_tend
      (.of_forall hH_ge1) ?_
    filter_upwards [hC_rate, hev_C_half, hev_nc_rate, hev_α_d, hev_δ_le1, hev_t_big] with
      k hCk hChalf hnc hαd hδ1 htbig
    have hαN : α k < (N : ℝ) := (hα_bd k).trans_le TF049.bound_le_N
    have hα_lt_d : α k < d := hαd.trans_lt (half_lt_self hd)
    have hαβ : α k < (N : ℝ) * (p - 1) := (hα_bd k).trans_le TF049.bound_le_beta
    have hnorm := TF049.actual_scale_length_pos hN hp hp2 (hq_gt k) (hu k)
    have hpot_le : TF049.pot N (α k) p (q k) (u k) 0 ≤
        TF046Ann.ρ p (q k) (u k) 0 * TF046M.nearCost N d 1 B (α k) :=
      TF046P.potential_le hN (hα_pos k) hαN hα_lt_d hm0
        (TF049.actual_rho_pos hN hp hp2 (hq_gt k) (hu k))
        (fun x y hxy => TF049.actual_rho_mono hN hp hp2 (hq_gt k) (hu k) hxy)
        hnorm.2.2.1 (hH_ge1 k)
    have heuler0 : TF049.Cval N (α k) p (q k) (u k) *
        (TF046Ann.θ N p (q k) (α k) * (TF046Ann.ρ p (q k) (u k) 0) ^ (2 / p - 1) +
          (1 - TF046Ann.θ N p (q k) (α k)) * (TF046Ann.ρ p (q k) (u k) 0) ^ (q k / p - 1)) ≤
        TF046Ann.ρ p (q k) (u k) 0 * TF046M.nearCost N d 1 B (α k) := by
      rw [← TF049.actual_pot_euler hN hp hp2 (hq_gt k) (hα_pos k) (hα_bd k) (hu k) 0]
      exact hpot_le
    obtain ⟨ht0, ht_le_θ, hθ_le1⟩ := TF046.theta_range hNpos hp (hq_gt k) (hα_pos k) hαβ
    have hθ0 : 0 ≤ TF046Ann.θ N p (q k) (α k) := (ht0.trans_le ht_le_θ).le
    have hC_pos : 0 < TF049.Cval N (α k) p (q k) (u k) := by linarith only [hChalf]
    have hμ_ge : β / 4 * (q k / p - 2) ≤
        TF046Ann.θ N p (q k) (α k) * (2 / p - 2) +
          (1 - TF046Ann.θ N p (q k) (α k)) * (q k / p - 2) := by
      rw [slope_identity hN hp (hq_gt k)]
      have hnk_le3 : q k / p ≤ 3 := by linarith only [hδ1]
      have hterm1 : 6 * m / ((N : ℝ) * β) * α k ≤ q k / p - 2 :=
        (le_div_iff₀ (hα_pos k)).mp htbig
      have hterm2 : 6 * m * α k ≤ (N : ℝ) * β * (q k / p - 2) := by
        have hmul := mul_le_mul_of_nonneg_left hterm1 (mul_pos hNpos hβ).le
        have hrew : (N : ℝ) * β * (6 * m / ((N : ℝ) * β) * α k) = 6 * m * α k := by
          field_simp [hNpos.ne', hβ.ne']
        linarith only [hmul, hrew]
      have hterm3 : 3 * m * (α k / (N : ℝ)) ≤ β / 2 * (q k / p - 2) := by
        rw [show 3 * m * (α k / (N : ℝ)) = (3 * m * α k) / (N : ℝ) by ring, div_le_iff₀ hNpos]
        linarith only [hterm2]
      have hterm4 : m * (q k / p) * (α k / (N : ℝ)) ≤ 3 * m * (α k / (N : ℝ)) := by
        have hpos_mα : 0 ≤ m * (α k / (N : ℝ)) := mul_nonneg hm0.le (div_nonneg (hα_pos k).le hNpos.le)
        have hmul := mul_le_mul_of_nonneg_right hnk_le3 hpos_mα
        linarith only [hmul]
      change β / 4 * (q k / p - 2) ≤ (β * (q k / p - 2) - m * (q k / p) * (α k / (N : ℝ))) / 2
      linarith only [hterm3, hterm4]
    have hμ_pos : 0 < TF046Ann.θ N p (q k) (α k) * (2 / p - 2) +
        (1 - TF046Ann.θ N p (q k) (α k)) * (q k / p - 2) :=
      lt_of_lt_of_le (mul_pos (by positivity) (hδ_pos k)) hμ_ge
    have hH_pos : 0 < TF046Ann.ρ p (q k) (u k) 0 := zero_lt_one.trans_le (hH_ge1 k)
    have hscalar := TF046P.scalar hH_pos hθ0 hθ_le1 hC_pos hμ_pos heuler0
    refine hscalar.trans (Real.exp_le_exp.mpr ?_)
    have hnum_le : TF046M.nearCost N d 1 B (α k) - TF049.Cval N (α k) p (q k) (u k) ≤
        (C_nc + K_C) * α k := by
      have hClo : 1 - K_C * α k ≤ TF049.Cval N (α k) p (q k) (u k) := by
        linarith only [(abs_le.mp hCk).1]
      linarith only [hnc, hClo]
    have hden_ge : β / 8 * (q k / p - 2) ≤ TF049.Cval N (α k) p (q k) (u k) *
        (TF046Ann.θ N p (q k) (α k) * (2 / p - 2) +
          (1 - TF046Ann.θ N p (q k) (α k)) * (q k / p - 2)) := by
      have hmul := mul_le_mul hChalf hμ_ge (mul_pos (by positivity) (hδ_pos k)).le hC_pos.le
      linarith only [hmul]
    have hstep1 : (TF046M.nearCost N d 1 B (α k) - TF049.Cval N (α k) p (q k) (u k)) /
        (TF049.Cval N (α k) p (q k) (u k) *
          (TF046Ann.θ N p (q k) (α k) * (2 / p - 2) +
            (1 - TF046Ann.θ N p (q k) (α k)) * (q k / p - 2))) ≤
        ((C_nc + K_C) * α k) / (β / 8 * (q k / p - 2)) := by
      calc
        (TF046M.nearCost N d 1 B (α k) - TF049.Cval N (α k) p (q k) (u k)) /
            (TF049.Cval N (α k) p (q k) (u k) *
              (TF046Ann.θ N p (q k) (α k) * (2 / p - 2) +
                (1 - TF046Ann.θ N p (q k) (α k)) * (q k / p - 2)))
          ≤ ((C_nc + K_C) * α k) /
              (TF049.Cval N (α k) p (q k) (u k) *
                (TF046Ann.θ N p (q k) (α k) * (2 / p - 2) +
                  (1 - TF046Ann.θ N p (q k) (α k)) * (q k / p - 2))) :=
            div_le_div_of_nonneg_right hnum_le (mul_pos hC_pos hμ_pos).le
        _ ≤ ((C_nc + K_C) * α k) / (β / 8 * (q k / p - 2)) :=
            div_le_div_of_nonneg_left (mul_nonneg (by positivity) (hα_pos k).le)
              (mul_pos (by positivity) (hδ_pos k)) hden_ge
    have hrew : ((C_nc + K_C) * α k) / (β / 8 * (q k / p - 2)) =
        K_peak / ((q k / p - 2) / α k) := by
      unfold K_peak
      field_simp [hβ.ne', (hδ_pos k).ne', (hα_pos k).ne']
    linarith only [hstep1, hrew]
  have hg_bd : ∃ K_g : ℝ, 0 < K_g ∧ ∀ᶠ k in atTop,
      TF046Ann.θ N p (q k) (α k) * (TF046Ann.ρ p (q k) (u k) 0) ^ (2 / p - 1) +
        (1 - TF046Ann.θ N p (q k) (α k)) * (TF046Ann.ρ p (q k) (u k) 0) ^ (q k / p - 1) ≤ K_g := by
    refine ⟨10, by norm_num, ?_⟩
    filter_upwards [hev_C_half, hev_nc_rate, hev_α_d,
      hpeak.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hα_tend.eventually (gt_mem_nhds (show 0 < 1 / C_nc by positivity))] with
      k hChalf hnc hαd hH2 hα_nc
    have hαN : α k < (N : ℝ) := (hα_bd k).trans_le TF049.bound_le_N
    have hα_lt_d : α k < d := hαd.trans_lt (half_lt_self hd)
    have hαβ : α k < (N : ℝ) * (p - 1) := (hα_bd k).trans_le TF049.bound_le_beta
    have hnorm := TF049.actual_scale_length_pos hN hp hp2 (hq_gt k) (hu k)
    have hpot_le : TF049.pot N (α k) p (q k) (u k) 0 ≤
        TF046Ann.ρ p (q k) (u k) 0 * TF046M.nearCost N d 1 B (α k) :=
      TF046P.potential_le hN (hα_pos k) hαN hα_lt_d hm0
        (TF049.actual_rho_pos hN hp hp2 (hq_gt k) (hu k))
        (fun x y hxy => TF049.actual_rho_mono hN hp hp2 (hq_gt k) (hu k) hxy)
        hnorm.2.2.1 (hH_ge1 k)
    have hnc_le2 : TF046M.nearCost N d 1 B (α k) ≤ 2 := by
      have h1 : C_nc * α k < 1 := by
        have := mul_lt_mul_of_pos_left hα_nc hC_nc
        rwa [mul_one_div_cancel hC_nc.ne'] at this
      linarith only [hnc, h1]
    have hpot_le4 : TF049.pot N (α k) p (q k) (u k) 0 ≤ 4 := by
      have hnc_nn : 0 ≤ TF046M.nearCost N d 1 B (α k) := by
        have hpos_m : 0 < TF046M.mass N (α k) := by
          unfold TF046M.mass
          have h1' := Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) - α k) / 2 by linarith)
          have h2' := Real.Gamma_pos_of_pos (show 0 < (N : ℝ) / 2 by positivity)
          have h3' := Real.Gamma_pos_of_pos (show 0 < α k / 2 + 1 by linarith [hα_pos k])
          positivity
        unfold TF046M.nearCost
        have hterm_nn : 0 ≤ B * (α k / (d - α k)) :=
          mul_nonneg hB_nn (div_nonneg (hα_pos k).le (sub_pos.mpr hα_lt_d).le)
        exact mul_nonneg hpos_m.le (by linarith only [hterm_nn])
      have hmul : TF046Ann.ρ p (q k) (u k) 0 * TF046M.nearCost N d 1 B (α k) ≤ 2 * 2 :=
        mul_le_mul hH2.le hnc_le2 hnc_nn (by norm_num)
      linarith only [hpot_le, hmul]
    have heuler := TF049.actual_pot_euler hN hp hp2 (hq_gt k) (hα_pos k) (hα_bd k) (hu k) 0
    have hg_nn : 0 ≤ TF046Ann.θ N p (q k) (α k) * (TF046Ann.ρ p (q k) (u k) 0) ^ (2 / p - 1) +
        (1 - TF046Ann.θ N p (q k) (α k)) * (TF046Ann.ρ p (q k) (u k) 0) ^ (q k / p - 1) := by
      obtain ⟨ht0, ht_le_θ, hθ_le1⟩ := TF046.theta_range hNpos hp (hq_gt k) (hα_pos k) hαβ
      have hρ0 := (TF049.actual_rho_pos hN hp hp2 (hq_gt k) (hu k) 0).le
      exact add_nonneg (mul_nonneg (ht0.trans_le ht_le_θ).le (Real.rpow_nonneg hρ0 _))
        (mul_nonneg (sub_nonneg.mpr hθ_le1) (Real.rpow_nonneg hρ0 _))
    rw [heuler] at hpot_le4
    nlinarith only [hChalf, hg_nn, hpot_le4]
  exact ⟨hpeak, hg_bd⟩

/-! ### Part 3: L2 convergence to ballTrial via Helly extraction -/

private lemma rpow_sq_le_rpow_m {m t : ℝ} (hm0 : 0 < m) (hm2 : m < 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 ≤ t ^ m ∧ (t ^ m = t ^ 2 → t = 0 ∨ t = 1) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · exact ⟨by simp [Real.zero_rpow hm0.ne'], fun _ => Or.inl rfl⟩
  · have hsplit : t ^ 2 = t ^ m * t ^ (2 - m) := by
      rw [← Real.rpow_two, ← Real.rpow_add ht_pos, add_sub_cancel]
    have hpow_le : t ^ (2 - m) ≤ 1 := Real.rpow_le_one ht0 ht1 (sub_nonneg.mpr hm2.le)
    have hle : t ^ 2 ≤ t ^ m := by
      rw [hsplit]
      exact mul_le_of_le_one_right (Real.rpow_pos_of_pos ht_pos m).le hpow_le
    refine ⟨hle, fun heq => Or.inr ?_⟩
    by_contra ht_ne1
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_ne1
    have hpow_lt : t ^ (2 - m) < 1 := Real.rpow_lt_one ht0 ht_lt1 (sub_pos.mpr hm2)
    have hlt : t ^ 2 < t ^ m := by
      rw [hsplit]
      have hmul := mul_lt_mul_of_pos_left hpow_lt (Real.rpow_pos_of_pos ht_pos m)
      simpa only [mul_one] using hmul
    exact hlt.ne heq.symm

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
              filter_upwards [ae_restrict_of_ae hne0, ae_restrict_mem measurableSet_ball] with
                x hx0 hx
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

private lemma fatou_rpow_le_one {N : ℕ} {m : ℝ} (hm0 : 0 < m)
    {f : ℕ → TF049.X N → ℝ} {g : TF049.X N → ℝ}
    (hf_pos : ∀ k x, 0 < f k x)
    (hf_cont : ∀ k, Continuous (f k))
    (hf_int : ∀ k, Integrable (fun x => (f k x) ^ m) volume)
    (hf_le : ∀ k, (∫ x, (f k x) ^ m) ≤ 1)
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_nn : ∀ᵐ x ∂volume, 0 ≤ g x)
    (hae_conv : ∀ᵐ x ∂volume, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    Integrable (fun x => (g x) ^ m) volume ∧ (∫ x, (g x) ^ m) ≤ 1 := by
  let fk : ℕ → TF049.X N → ℝ≥0∞ := fun k x => ENNReal.ofReal ((f k x) ^ m)
  have hfk_meas (k : ℕ) : Measurable (fk k) :=
    ((hf_cont k).measurable.pow_const m).ennreal_ofReal
  have hfk_int (k : ℕ) : (∫⁻ x : TF049.X N, fk k x) ≤ 1 := by
    have heq := ofReal_integral_eq_lintegral_ofReal (hf_int k)
      (.of_forall fun x => (Real.rpow_pos_of_pos (hf_pos k x) m).le)
    rw [← heq]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hf_le k)
  have hliminf_eq : ∀ᵐ x : TF049.X N ∂volume,
      ENNReal.ofReal ((g x) ^ m) = liminf (fun k => fk k x) atTop := by
    filter_upwards [hae_conv] with x hconv
    have hpow : Tendsto (fun k => (f k x) ^ m) atTop (𝓝 ((g x) ^ m)) :=
      (Real.continuousAt_rpow_const (g x) m (Or.inr hm0.le)).tendsto.comp hconv
    exact (ENNReal.continuous_ofReal.tendsto _ |>.comp hpow).liminf_eq.symm
  have hlint_le : (∫⁻ x : TF049.X N, ENNReal.ofReal ((g x) ^ m)) ≤ 1 := by
    calc
      (∫⁻ x : TF049.X N, ENNReal.ofReal ((g x) ^ m))
        = ∫⁻ x : TF049.X N, liminf (fun k => fk k x) atTop := lintegral_congr_ae hliminf_eq
      _ ≤ liminf (fun k => ∫⁻ x : TF049.X N, fk k x) atTop := lintegral_liminf_le hfk_meas
      _ ≤ 1 := liminf_le_of_frequently_le' (Eventually.of_forall hfk_int).frequently
  have hgm_meas : AEStronglyMeasurable (fun x : TF049.X N => (g x) ^ m) volume :=
    (Real.continuous_rpow_const hm0.le).comp_aestronglyMeasurable hg_meas
  have hgm_int : Integrable (fun x : TF049.X N => (g x) ^ m) volume := by
    refine ⟨hgm_meas, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : (fun x : TF049.X N => ‖(g x) ^ m‖ₑ) =ᵐ[volume]
        (fun x : TF049.X N => ENNReal.ofReal ((g x) ^ m)) := by
      filter_upwards [hg_nn] with x hx
      exact Real.eNorm_eq_ofReal (Real.rpow_nonneg hx m)
    rw [lintegral_congr_ae hnorm]
    exact hlint_le.trans_lt ENNReal.one_lt_top
  refine ⟨hgm_int, ?_⟩
  have hreal : ENNReal.ofReal (∫ x : TF049.X N, (g x) ^ m) ≤ ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hgm_int
      (hg_nn.mono fun x hx => Real.rpow_nonneg hx m), ENNReal.ofReal_one]
    exact hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hreal

private lemma l2_dom_of_peak_le_two {N : ℕ} {m : ℝ} (hN : 2 ≤ N) (hm0 : 0 < m) (hm2 : m < 2)
    {a : ℕ → TF049.X N → ℝ}
    (ha_pos : ∀ j x, 0 < a j x)
    (ha_mono : ∀ j (x y : TF049.X N), ‖x‖ ≤ ‖y‖ → a j y ≤ a j x)
    (ha_m : ∀ j, (∫ x : TF049.X N, (a j x) ^ m) = 1)
    (ha_le2 : ∀ j x, a j x ≤ 2) :
    ∃ dom : TF049.X N → ℝ, Integrable dom volume ∧ ∀ j x, (a j x) ^ 2 ≤ dom x := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let d₁ : ℝ := (N : ℝ) * (2 / m - 1)
  have hd₁ : 0 < d₁ := by
    unfold d₁
    exact mul_pos hNpos (sub_pos.mpr ((one_lt_div hm0).mpr hm2))
  let B_env : ℝ := TF046P.envelope N m
  let dom : TF049.X N → ℝ := fun x =>
    (Metric.ball (0 : TF049.X N) 1).indicator (fun _ => (4 : ℝ)) x +
      B_env ^ 2 * TF046M.powCut N (0 - d₁) (Ici 1) x
  have hfin : volume (Metric.ball (0 : TF049.X N) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hball_int : Integrable
      ((Metric.ball (0 : TF049.X N) 1).indicator (fun _ => (4 : ℝ))) volume :=
    (integrableOn_const hfin).integrable_indicator measurableSet_ball
  have hfar_int : Integrable (fun x => B_env ^ 2 * TF046M.powCut N (0 - d₁) (Ici 1) x) volume :=
    (powCut_far_integrable hN hd₁).const_mul (B_env ^ 2)
  have hdom_int : Integrable dom volume := hball_int.add hfar_int
  refine ⟨dom, hdom_int, fun j x => ?_⟩
  by_cases hx1 : ‖x‖ < 1
  · have hmem : x ∈ Metric.ball (0 : TF049.X N) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx1
    have hsq : (a j x) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (ha_pos j x).le (ha_le2 j x) 2
      linarith only [this]
    dsimp only [dom]
    rw [Set.indicator_of_mem hmem]
    exact le_add_of_le_of_nonneg hsq
      (mul_nonneg (sq_nonneg B_env) (powCut_nonneg (0 - d₁) (Ici 1) x))
  · have hge1 : 1 ≤ ‖x‖ := le_of_not_gt hx1
    have hxp : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hge1
    have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
    have hnot : x ∉ Metric.ball (0 : TF049.X N) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx1
    have henv : a j x ≤ B_env * ‖x‖ ^ (-((N : ℝ) / m)) :=
      TF046P.envelope_bound hm0 (ha_pos j) (ha_mono j) (ha_m j) hge1
    have hsq : (a j x) ^ 2 ≤ (B_env * ‖x‖ ^ (-((N : ℝ) / m))) ^ 2 :=
      pow_le_pow_left₀ (ha_pos j x).le henv 2
    have hcut : TF046M.powCut N (0 - d₁) (Ici 1) x = ‖x‖ ^ (0 - d₁ - (N : ℝ)) := by
      unfold TF046M.powCut
      simp [hx0, Set.indicator_of_mem (show ‖x‖ ∈ Ici (1 : ℝ) from hge1)]
    have hpow_eq : (B_env * ‖x‖ ^ (-((N : ℝ) / m))) ^ 2 =
        B_env ^ 2 * ‖x‖ ^ (0 - d₁ - (N : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-((N : ℝ) / m))) 2, ← Real.rpow_mul hxp.le]
      have hexp : -((N : ℝ) / m) * (2 : ℕ) = 0 - d₁ - (N : ℝ) := by
        unfold d₁; push_cast; field_simp [hm0.ne']; ring
      rw [hexp]
    dsimp only [dom]
    rw [Set.indicator_of_notMem hnot, zero_add, hcut, ← hpow_eq]
    exact hsq

private lemma helly_subseq_massL2_tendsto {N : ℕ} {m : ℝ}
    (hN : 2 ≤ N) (hm0 : 0 < m) (hm2 : m < 2)
    {a : ℕ → TF049.X N → ℝ}
    (ha_pos : ∀ j x, 0 < a j x)
    (ha_cont : ∀ j, Continuous (a j))
    (ha_mono : ∀ j (x y : TF049.X N), ‖x‖ ≤ ‖y‖ → a j y ≤ a j x)
    (ha_m : ∀ j, (∫ x : TF049.X N, (a j x) ^ m) = 1)
    (ha_le2 : ∀ j x, a j x ≤ 2)
    (ha_L2_tend : Tendsto (fun j => ∫ x : TF049.X N, (a j x) ^ 2) atTop (𝓝 1))
    (ha_peak_tend : Tendsto (fun j => a j 0) atTop (𝓝 1)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k => massL2 (a (σ k) - ballTrial N)) atTop (𝓝 0) := by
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
  obtain ⟨dom, hdom_int, ha_sq_le_dom⟩ :=
    l2_dom_of_peak_le_two hN hm0 hm2 ha_pos ha_mono ha_m ha_le2
  obtain ⟨σ, hσ, F, hF_anti, hF_nn, hD_count, hF_conv⟩ :=
    TF153Prior.TfcTf000.Window32Profile.positive_radius_helly_subsequence
      hg_anti hg_nn (fun r _ => ⟨2, fun j => ha_le2 j (r • e₀)⟩)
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
    filter_upwards [hae_conv] with x hconv
    exact le_of_tendsto (hconv.pow 2) (.of_forall fun k => ha_sq_le_dom (σ k) x)
  have hF_nn_ae : ∀ᵐ x : TF049.X N ∂volume, 0 ≤ F ‖x‖ := by
    filter_upwards [hne0] with x hx0
    exact hF_nn ‖x‖ (norm_pos_iff.mpr hx0)
  have hF_le1_ae : ∀ᵐ x : TF049.X N ∂volume, F ‖x‖ ≤ 1 := by
    have hpeak_sub : Tendsto (fun k => a (σ k) 0) atTop (𝓝 1) :=
      ha_peak_tend.comp hσ.tendsto_atTop
    filter_upwards [hae_conv] with x hconv
    exact le_of_tendsto_of_tendsto hconv hpeak_sub
      (.of_forall fun k => ha_mono (σ k) 0 x (by simp))
  have hF_int2 : Integrable (fun x : TF049.X N => (F ‖x‖) ^ 2) volume := by
    refine hdom_int.mono' (hF_meas.pow 2) ?_
    filter_upwards [hF_sq_le_dom] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  have hL2_F_eq : (∫ x : TF049.X N, (F ‖x‖) ^ 2) = 1 := by
    have hdct : Tendsto (fun k => ∫ x : TF049.X N, (a (σ k) x) ^ 2) atTop
        (𝓝 (∫ x : TF049.X N, (F ‖x‖) ^ 2)) := by
      refine tendsto_integral_of_dominated_convergence dom
        (fun k => ((ha_cont (σ k)).pow 2).aestronglyMeasurable) hdom_int
        (fun k => .of_forall fun x => ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact ha_sq_le_dom (σ k) x
      · filter_upwards [hae_conv] with x hconv
        exact hconv.pow 2
    exact tendsto_nhds_unique hdct (ha_L2_tend.comp hσ.tendsto_atTop)
  have hdiff_F_tendsto : Tendsto (fun k => ∫ x : TF049.X N, (a (σ k) x - F ‖x‖) ^ 2)
      atTop (𝓝 0) := by
    have hdct : Tendsto (fun k => ∫ x : TF049.X N, (a (σ k) x - F ‖x‖) ^ 2) atTop
        (𝓝 (∫ _x : TF049.X N, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 2 * dom x)
        (fun k => ((ha_cont (σ k)).aestronglyMeasurable.sub hF_meas).pow 2)
        (hdom_int.const_mul 2) (fun k => ?_) ?_
      · filter_upwards [hF_sq_le_dom, hF_nn_ae] with x hFdom hFnn
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := ha_sq_le_dom (σ k) x
        have h2 : 0 ≤ a (σ k) x * F ‖x‖ := mul_nonneg (ha_pos (σ k) x).le hFnn
        nlinarith only [h1, hFdom, h2]
      · filter_upwards [hae_conv] with x hconv
        have hsub : Tendsto (fun k => a (σ k) x - F ‖x‖) atTop (𝓝 0) := by
          simpa only [sub_self] using hconv.sub (tendsto_const_nhds (x := F ‖x‖))
        simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hsub.pow 2
    simpa only [integral_zero] using hdct
  obtain ⟨hFm_int, hFm_le⟩ := fatou_rpow_le_one hm0 (fun k => ha_pos (σ k))
    (fun k => ha_cont (σ k)) (fun k => integrable_of_integral_eq_one (ha_m (σ k)))
    (fun k => (ha_m (σ k)).le) hF_meas hF_nn_ae hae_conv
  let Δ : TF049.X N → ℝ := fun x => (F ‖x‖) ^ m - (F ‖x‖) ^ 2
  have hΔ_int : Integrable Δ volume := hFm_int.sub hF_int2
  have hΔ_nn : 0 ≤ᵐ[volume] Δ := by
    filter_upwards [hF_nn_ae, hF_le1_ae] with x hx0 hx1
    exact sub_nonneg.mpr (rpow_sq_le_rpow_m hm0 hm2 hx0 hx1).1
  have hΔ_int_zero : (∫ x : TF049.X N, Δ x) = 0 := by
    have hge0 : 0 ≤ ∫ x : TF049.X N, Δ x := integral_nonneg_of_ae hΔ_nn
    have hle0 : (∫ x : TF049.X N, Δ x) ≤ 0 := by
      dsimp only [Δ]
      rw [integral_sub hFm_int hF_int2, hL2_F_eq]
      linarith only [hFm_le]
    exact le_antisymm hle0 hge0
  have hΔ_ae0 : Δ =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hΔ_nn hΔ_int).mp hΔ_int_zero
  have hF_01 : ∀ᵐ x : TF049.X N ∂volume, F ‖x‖ = 0 ∨ F ‖x‖ = 1 := by
    filter_upwards [hF_nn_ae, hF_le1_ae, hΔ_ae0] with x hx0 hx1 hΔx
    exact (rpow_sq_le_rpow_m hm0 hm2 hx0 hx1).2 (sub_eq_zero.mp hΔx)
  have hF_ball : (fun x : TF049.X N => F ‖x‖) =ᵐ[volume] ballTrial N :=
    limit_profile_eq_ballTrial hN hF_anti hF_int2 hL2_F_eq hF_01
  refine ⟨σ, hσ, ?_⟩
  apply hdiff_F_tendsto.congr'
  refine .of_forall fun k => ?_
  unfold massL2 lebesgue
  apply integral_congr_ae
  filter_upwards [hF_ball] with x hx
  simp only [Pi.sub_apply, sq_abs, hx]

private lemma sequence_rho_ball_L2_tendsto {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u : ℕ → TF049.X N → ℝ}
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (hu : ∀ k, TF049.actual N (α k) p (q k) (u k))
    (hL2_tend : Tendsto (fun k => ∫ x : TF049.X N, (TF046Ann.ρ p (q k) (u k) x) ^ 2) atTop (𝓝 1))
    (hpeak : Tendsto (fun k => TF046Ann.ρ p (q k) (u k) 0) atTop (𝓝 1)) :
    Tendsto (fun k => massL2 (TF046Ann.ρ p (q k) (u k) - ballTrial N)) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨e, he, hnot_ev⟩ := hnot
  obtain ⟨τ₀, hτ₀_mono, hτ₀_bad⟩ := extraction_of_frequently_atTop hnot_ev
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (hpeak.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let τ : ℕ → ℕ := fun j => τ₀ (j + k₀)
  have hτ_mono : StrictMono τ := fun a b hab => hτ₀_mono (Nat.add_lt_add_right hab k₀)
  have hmass_ge : ∀ j, e ≤ massL2 (TF046Ann.ρ p (q (τ j)) (u (τ j)) - ballTrial N) := by
    intro j
    have hbj := hτ₀_bad (j + k₀)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (massL2_nonneg _)] at hbj
  have hpeak_le2 : ∀ j, TF046Ann.ρ p (q (τ j)) (u (τ j)) 0 ≤ 2 := by
    intro j
    have hge : k₀ ≤ τ j := le_trans (Nat.le_add_left k₀ j) (hτ₀_mono.id_le (j + k₀))
    exact (hk₀ (τ j) hge).le
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq_gt : ∀ k, 2 * p < q k := fun k => (lt_div_iff₀ hp0).mp (by linarith [hδ_pos k])
  let m : ℝ := 2 / p
  have hm0 : 0 < m := div_pos two_pos hp0
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  let a : ℕ → TF049.X N → ℝ := fun j => TF046Ann.ρ p (q (τ j)) (u (τ j))
  have ha_pos (j : ℕ) (x : TF049.X N) : 0 < a j x :=
    TF049.actual_rho_pos hN hp hp2 (hq_gt (τ j)) (hu (τ j)) x
  have ha_cont (j : ℕ) : Continuous (a j) :=
    TF049.actual_rho_cont hN hp hp2 (hq_gt (τ j)) (hu (τ j))
  have ha_mono (j : ℕ) (x y : TF049.X N) (hxy : ‖x‖ ≤ ‖y‖) : a j y ≤ a j x :=
    TF049.actual_rho_mono hN hp hp2 (hq_gt (τ j)) (hu (τ j)) hxy
  have ha_m (j : ℕ) : (∫ x : TF049.X N, (a j x) ^ m) = 1 :=
    (TF049.actual_scale_length_pos hN hp hp2 (hq_gt (τ j)) (hu (τ j))).2.2.1
  have ha_le2 (j : ℕ) (x : TF049.X N) : a j x ≤ 2 :=
    (ha_mono j 0 x (by simp)).trans (hpeak_le2 j)
  obtain ⟨σ, -, hmass_tendsto⟩ := helly_subseq_massL2_tendsto hN hm0 hm2
    ha_pos ha_cont ha_mono ha_m ha_le2
    (hL2_tend.comp hτ_mono.tendsto_atTop) (hpeak.comp hτ_mono.tendsto_atTop)
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hmass_tendsto e he).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (massL2_nonneg _)] at hk
  exact (hmass_ge (σ k)).not_gt hk

/-! ### Part 4: Uniform bulk/exterior convergence and main theorem -/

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

private lemma sequence_rho_annuli {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u : ℕ → TF049.X N → ℝ}
    (hα_pos : ∀ k, 0 < α k)
    (hα_bd : ∀ k, α k < TF049.bound N p)
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (hu : ∀ k, TF049.actual N (α k) p (q k) (u k))
    (hpeak : Tendsto (fun k => TF046Ann.ρ p (q k) (u k) 0) atTop (𝓝 1))
    (hball_L2 : Tendsto (fun k => massL2 (TF046Ann.ρ p (q k) (u k) - ballTrial N)) atTop (𝓝 0))
    {ε η : ℝ} (hε : 0 < ε) (hεR : ε < TF046Ann.R N / 4) (hη : 0 < η) :
    ∀ᶠ k in atTop,
      (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - ε →
        |TF046Ann.ρ p (q k) (u k) x - 1| < η) ∧
      (∀ x : TF049.X N, TF046Ann.R N + ε ≤ ‖x‖ →
        |TF046Ann.ρ p (q k) (u k) x| < η) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq_gt : ∀ k, 2 * p < q k := fun k => (lt_div_iff₀ hp0).mp (by linarith [hδ_pos k])
  have hR : 0 < TF046Ann.R N := TF049.R_pos N
  have hvin : 0 < volume.real {x : TF049.X N | TF046Ann.R N - ε < ‖x‖ ∧ ‖x‖ < TF046Ann.R N} :=
    annulus_volume_pos hN (by linarith) (by linarith)
  have hvout : 0 < volume.real {x : TF049.X N | TF046Ann.R N < ‖x‖ ∧ ‖x‖ < TF046Ann.R N + ε} :=
    annulus_volume_pos hN hR.le (by linarith)
  let thresh : ℝ := min
    (volume.real {x : TF049.X N | TF046Ann.R N - ε < ‖x‖ ∧ ‖x‖ < TF046Ann.R N} * η ^ 2)
    (volume.real {x : TF049.X N | TF046Ann.R N < ‖x‖ ∧ ‖x‖ < TF046Ann.R N + ε} * η ^ 2)
  have hthresh : 0 < thresh := by unfold thresh; positivity
  filter_upwards [Metric.tendsto_nhds.mp hball_L2 thresh hthresh,
    Metric.tendsto_nhds.mp hpeak η hη] with k hm hpk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (massL2_nonneg _)] at hm
  rw [Real.dist_eq] at hpk
  have hmem := actual_rho_memLp_two hN hp hp2 (hq_gt k) (hα_pos k) (hα_bd k) (hu k)
  obtain ⟨y_in, hy_in1, hy_in2, hdist_in⟩ := annulus_point_of_massL2_lt hmem
    hη (hm.trans_le (min_le_left _ _))
  obtain ⟨y_out, hy_out1, hy_out2, hdist_out⟩ := annulus_point_of_massL2_lt hmem
    hη (hm.trans_le (min_le_right _ _))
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
    have hlo : TF046Ann.ρ p (q k) (u k) y_in ≤ TF046Ann.ρ p (q k) (u k) x :=
      TF049.actual_rho_mono hN hp hp2 (hq_gt k) (hu k) (hx.trans hy_in1.le)
    have hhi : TF046Ann.ρ p (q k) (u k) x ≤ TF046Ann.ρ p (q k) (u k) 0 :=
      TF049.actual_rho_mono hN hp hp2 (hq_gt k) (hu k) (by simp)
    exact abs_lt.mpr ⟨by linarith only [hlo, (abs_lt.mp hdist_in).1],
      by linarith only [hhi, (abs_lt.mp hpk).2]⟩
  · intro x hx
    have hpos_x : 0 < TF046Ann.ρ p (q k) (u k) x :=
      TF049.actual_rho_pos hN hp hp2 (hq_gt k) (hu k) x
    have hhi : TF046Ann.ρ p (q k) (u k) x ≤ TF046Ann.ρ p (q k) (u k) y_out :=
      TF049.actual_rho_mono hN hp hp2 (hq_gt k) (hu k) (hy_out2.le.trans hx)
    rw [abs_of_pos hpos_x]
    exact lt_of_le_of_lt hhi (lt_of_le_of_lt (le_abs_self _) hdist_out)

/-! ### Main Theorem -/

theorem large_t_sequence_capture {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u : ℕ → TF049.X N → ℝ}
    (hα_pos : ∀ k, 0 < α k)
    (hα_bd : ∀ k, α k < TF049.bound N p)
    (hα_tend : Tendsto α atTop (𝓝 0))
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (hδ_tend : Tendsto (fun k => q k / p - 2) atTop (𝓝 0))
    (ht_tend : Tendsto (fun k => (q k / p - 2) / α k) atTop atTop)
    (hu : ∀ k, TF049.actual N (α k) p (q k) (u k)) :
    (∃ K_C : ℝ, 0 < K_C ∧ ∀ᶠ k in atTop,
      |TF049.Cval N (α k) p (q k) (u k) - 1| ≤ K_C * α k) ∧
    Tendsto (fun k => TF046Ann.ρ p (q k) (u k) 0) atTop (𝓝 1) ∧
    (∃ K_g : ℝ, 0 < K_g ∧ ∀ᶠ k in atTop,
      TF046Ann.θ N p (q k) (α k) * (TF046Ann.ρ p (q k) (u k) 0) ^ (2 / p - 1) +
        (1 - TF046Ann.θ N p (q k) (α k)) * (TF046Ann.ρ p (q k) (u k) 0) ^ (q k / p - 1) ≤ K_g) ∧
    (∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop,
        (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - ε →
          |TF046Ann.ρ p (q k) (u k) x - 1| < η) ∧
        (∀ x : TF049.X N, TF046Ann.R N + ε ≤ ‖x‖ →
          |TF046Ann.ρ p (q k) (u k) x| < η)) := by
  obtain ⟨⟨K_C, hK_C, hC_rate⟩, hL2_tend⟩ :=
    sequence_Cval_and_L2 hN hp hp2 hα_pos hα_bd hα_tend hδ_pos hu
  obtain ⟨hpeak, hg_bd⟩ :=
    sequence_peak_tendsto_and_g_bound hN hp hp2 hα_pos hα_bd hα_tend
      hδ_pos hδ_tend ht_tend hu hK_C hC_rate
  have hball_L2 := sequence_rho_ball_L2_tendsto hN hp hp2 hδ_pos hu hL2_tend hpeak
  refine ⟨⟨K_C, hK_C, hC_rate⟩, hpeak, hg_bd, fun ε hε hεR η hη => ?_⟩
  exact sequence_rho_annuli hN hp hp2 hα_pos hα_bd hδ_pos hu hpeak hball_L2 hε hεR hη

end TF054
end
