import Conjectures.Tfc.Tf093SmoothTests.Trial

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

noncomputable section

namespace Tf093

/-- Elementary bound: for 0 < t ≤ L (with L ≥ 1), |log t| ≤ 4 * t^(-1/4) + log L. -/
lemma abs_log_le_const_add_rpow {t L : ℝ} (ht : 0 < t) (htL : t ≤ L) (hL : 1 ≤ L) :
    |Real.log t| ≤ 4 * t ^ (-(1 : ℝ) / 4) + Real.log L := by
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL
  have hrpow_nn : 0 ≤ t ^ (-(1 : ℝ) / 4) := Real.rpow_nonneg ht.le _
  rcases le_or_gt 1 t with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have := Real.log_le_log ht htL
    linarith
  · rw [abs_of_nonpos (Real.log_nonpos ht.le h1.le)]
    have hu_pos : 0 < t ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos ht _
    have hlog_inv := Real.log_le_sub_one_of_pos hu_pos
    rw [Real.log_rpow ht] at hlog_inv
    linarith

/-- Integrability of radial functions of (R - ‖x‖) on ball 0 R via polar coordinates from Tf027. -/
lemma radial_rpow_integrable_ball {p : ℝ} (hp : -(1 : ℝ) < p) :
    Integrable (fun x : X => B x * (R - ‖x‖) ^ p) volume := by
  let f : X → ℝ := fun x => B x * (R - ‖x‖) ^ p
  have hf_meas : Measurable f := by
    have hB : Measurable B := by rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
    exact hB.mul ((measurable_const.sub measurable_norm).pow_const p)
  have hf_nn : ∀ x : X, 0 ≤ f x := by
    intro x
    dsimp [f]; unfold B
    split_ifs with hx
    · rw [one_mul]; exact Real.rpow_nonneg (by linarith) p
    · rw [zero_mul]
  -- Compute lintegral via polar coordinates `measurePreserving_homeomorphUnitSphereProd`.
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall hf_nn)]
  have hne : ∀ᵐ x ∂(volume : Measure X), x ≠ (0 : X) := volume.ae_ne (0 : X)
  have hcompl : (∫⁻ x : X, ENNReal.ofReal (f x)) =
      ∫⁻ x : ({(0 : X)}ᶜ : Set X), ENNReal.ofReal (f x.1)
        ∂(volume : Measure X).comap Subtype.val := by
    symm
    rw [lintegral_subtype_comap (measurableSet_singleton (0 : X)).compl
      (fun x : X => ENNReal.ofReal (f x)), restrict_compl_singleton]
  rw [hcompl]
  let g : (Metric.sphere (0 : X) 1) × Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (f (z.2.1 • z.1.1))
  have hmp := (volume : Measure X).measurePreserving_homeomorphUnitSphereProd
  have heq_polar : (∫⁻ x : ({(0 : X)}ᶜ : Set X), ENNReal.ofReal (f x.1)
        ∂(volume : Measure X).comap Subtype.val) =
      ∫⁻ z, g z ∂((volume : Measure X).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have h := hmp.lintegral_comp_emb (homeomorphUnitSphereProd X).measurableEmbedding g
    rw [finrank_euclideanSpace_fin] at h
    norm_num at h
    rw [← h]
    refine lintegral_congr fun a => ?_
    dsimp [g]
    have hsymm := congrArg Subtype.val ((homeomorphUnitSphereProd X).symm_apply_apply a)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at hsymm
    rw [hsymm]
  rw [heq_polar]
  have hg_meas : Measurable g := by
    dsimp [g]
    exact (hf_meas.comp ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst))).ennreal_ofReal
  rw [lintegral_prod g hg_meas.aemeasurable]
  have hinner : ∀ θ : Metric.sphere (0 : X) 1,
      (∫⁻ r : Ioi (0 : ℝ), g (θ, r) ∂Measure.volumeIoiPow 2) ≤
      ENNReal.ofReal (R ^ 2 * (R ^ (p + 1) / (p + 1))) := by
    intro θ
    unfold Measure.volumeIoiPow
    have hwd := lintegral_withDensity_eq_lintegral_mul₀
      (μ := (volume : Measure ℝ).comap Subtype.val)
      (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2))
      (g := fun r : Ioi (0 : ℝ) => g (θ, r))
      (measurable_subtype_coe.pow_const 2).ennreal_ofReal.aemeasurable
      (hg_meas.comp measurable_prodMk_left).aemeasurable
    rw [hwd]
    change (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 ^ 2) * ENNReal.ofReal (f (r.1 • θ.1))
        ∂volume.comap Subtype.val) ≤ _
    rw [lintegral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (f (r • θ.1)))]
    have hle : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (f (r • θ.1)) ≤
        (Ioo (0 : ℝ) R).indicator (fun r => ENNReal.ofReal (R ^ 2 * (R - r) ^ p)) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ‖r • θ.1‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le,
          show ‖θ.1‖ = 1 by simp, mul_one]
      by_cases hlt : r < R
      · have hm : r ∈ Ioo (0 : ℝ) R := ⟨hr_pos, hlt⟩
        rw [indicator_of_mem hm, ← ENNReal.ofReal_mul (sq_nonneg r)]
        apply ENNReal.ofReal_le_ofReal
        dsimp [f]; unfold B
        rw [hnorm, ite_eq_left hlt, one_mul]
        have hr2 : r ^ 2 ≤ R ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hr2 (Real.rpow_nonneg (by linarith) p)
      · have hnm : r ∉ Ioo (0 : ℝ) R := fun h => hlt h.2
        rw [indicator_of_notMem hnm]
        dsimp [f]; unfold B
        rw [hnorm, ite_eq_right hlt, zero_mul, ENNReal.ofReal_zero, mul_zero]
    have hstep1 : (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (f (r • θ.1))) ≤
        ∫⁻ r in Ioi (0 : ℝ),
          (Ioo (0 : ℝ) R).indicator (fun r => ENNReal.ofReal (R ^ 2 * (R - r) ^ p)) r :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hle)
    refine hstep1.trans ?_
    rw [setLIntegral_indicator measurableSet_Ioo]
    have hinter : Ioo (0 : ℝ) R ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) R :=
      inter_eq_left.mpr (fun r hr => hr.1)
    rw [hinter]
    -- Now ∫⁻ r in Ioo 0 R, ofReal (R^2 * (R - r)^p) = ofReal (R^2 * R^(p+1)/(p+1)).
    have hsub_int : IntegrableOn (fun r : ℝ => R ^ 2 * (R - r) ^ p) (Ioo 0 R) volume := by
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ p) volume 0 R :=
        intervalIntegral.intervalIntegrable_rpow' hp
      have h2 : IntervalIntegrable (fun r : ℝ => (R - r) ^ p) volume 0 R := by
        simpa using (h1.comp_sub_left R).symm
      have h3 : IntegrableOn (fun r : ℝ => (R - r) ^ p) (Ioc 0 R) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le R_pos.le).mp h2
      exact (h3.mono_set Ioo_subset_Ioc_self).const_mul (R ^ 2)
    have hval : (∫ r in Ioo (0 : ℝ) R, R ^ 2 * (R - r) ^ p) = R ^ 2 * (R ^ (p + 1) / (p + 1)) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le R_pos.le,
        intervalIntegral.integral_comp_sub_left (fun u => u ^ p) R, sub_self, sub_zero,
        integral_rpow (Or.inl hp)]
      have hp1 : p + 1 ≠ 0 := by linarith
      rw [Real.zero_rpow hp1, sub_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
        mul_nonneg (sq_nonneg R) (Real.rpow_nonneg (by linarith [hr.2]) p)), hval]
  have hfin : (∫⁻ θ : Metric.sphere (0 : X) 1,
      ∫⁻ r : Ioi (0 : ℝ), g (θ, r) ∂Measure.volumeIoiPow 2
        ∂(volume : Measure X).toSphere) ≤
      (volume : Measure X).toSphere univ *
        ENNReal.ofReal (R ^ 2 * (R ^ (p + 1) / (p + 1))) := by
    calc
      _ ≤ ∫⁻ _θ : Metric.sphere (0 : X) 1,
            ENNReal.ofReal (R ^ 2 * (R ^ (p + 1) / (p + 1)))
              ∂(volume : Measure X).toSphere := lintegral_mono hinner
      _ = _ := by rw [lintegral_const, mul_comm]
  have hmeas_fin : (volume : Measure X).toSphere univ < ⊤ := measure_lt_top _ _
  exact lt_of_le_of_lt hfin (ENNReal.mul_lt_top hmeas_fin ENNReal.ofReal_lt_top)

lemma B_mul_abs_log_R_sub_integrable :
    Integrable (fun x : X => B x * |Real.log (R - ‖x‖)|) volume := by
  let L := max R 1
  have hL : 1 ≤ L := le_max_right R 1
  have hB_int : Integrable B volume := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
  have hrpow_int : Integrable (fun x : X => B x * (R - ‖x‖) ^ (-(1 : ℝ) / 4)) volume :=
    radial_rpow_integrable_ball (by norm_num)
  have hdom : Integrable (fun x : X => 4 * (B x * (R - ‖x‖) ^ (-(1 : ℝ) / 4)) +
      Real.log L * B x) volume :=
    (hrpow_int.const_mul 4).add (hB_int.const_mul (Real.log L))
  have hB_meas : Measurable B := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
  have hm : Measurable (fun x : X => B x * |Real.log (R - ‖x‖)|) :=
    hB_meas.mul ((measurable_const.sub measurable_norm).log.abs)
  refine hdom.mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
  by_cases hx : ‖x‖ < R
  · rw [B, ite_eq_left hx, one_mul, one_mul, mul_one, Real.norm_eq_abs, abs_abs]
    exact abs_log_le_const_add_rpow (by linarith) (by linarith [norm_nonneg x, le_max_left R 1]) hL
  · rw [B, ite_eq_right hx]; simp

lemma B_mul_abs_log_R2_sub_integrable :
    Integrable (fun x : X => B x * |Real.log (R ^ 2 - ‖x‖ ^ 2)|) volume := by
  have hB_int : Integrable B volume := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
  have h1 := B_mul_abs_log_R_sub_integrable
  let C1 := |Real.log R| + |Real.log (2 * R)|
  have hdom : Integrable (fun x : X => B x * |Real.log (R - ‖x‖)| + C1 * B x) volume :=
    h1.add (hB_int.const_mul C1)
  have hB_meas : Measurable B := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
  have hm : Measurable (fun x : X => B x * |Real.log (R ^ 2 - ‖x‖ ^ 2)|) :=
    hB_meas.mul ((measurable_const.sub (measurable_norm.pow_const 2)).log.abs)
  refine hdom.mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
  by_cases hx : ‖x‖ < R
  · rw [B, ite_eq_left hx, one_mul, one_mul, mul_one, Real.norm_eq_abs, abs_abs]
    have hfac : R ^ 2 - ‖x‖ ^ 2 = (R - ‖x‖) * (R + ‖x‖) := by ring
    rw [hfac, Real.log_mul (by linarith) (by linarith [R_pos, norm_nonneg x])]
    have hadd_lo : R ≤ R + ‖x‖ := by linarith [norm_nonneg x]
    have hadd_hi : R + ‖x‖ ≤ 2 * R := by linarith
    have hl1 := Real.log_le_log R_pos hadd_lo
    have hl2 := Real.log_le_log (by linarith [R_pos, norm_nonneg x]) hadd_hi
    have hlog_add : |Real.log (R + ‖x‖)| ≤ C1 := by
      dsimp [C1]; rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log R), abs_nonneg (Real.log (2 * R))]
      · linarith [le_abs_self (Real.log (2 * R)), abs_nonneg (Real.log R)]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [B, ite_eq_right hx]; simp

lemma B_mul_K_sq_integrable :
    Integrable (fun x : X => B x * (K x) ^ 2) volume := by
  let L := max R 1
  have hL : 1 ≤ L := le_max_right R 1
  have hB_int : Integrable B volume := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
  have hrpow_int : Integrable (fun x : X => B x * (R - ‖x‖) ^ (-(1 : ℝ) / 2)) volume :=
    radial_rpow_integrable_ball (by norm_num)
  let C0 := |κ| + (|Real.log R| + |Real.log (2 * R)| + Real.log L) / 2
  have hC0_nn : 0 ≤ C0 := by dsimp [C0]; have := Real.log_nonneg hL; positivity
  have hdom : Integrable (fun x : X => 2 * C0 ^ 2 * B x +
      8 * (B x * (R - ‖x‖) ^ (-(1 : ℝ) / 2))) volume :=
    (hB_int.const_mul (2 * C0 ^ 2)).add (hrpow_int.const_mul 8)
  have hB_meas : Measurable B := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
  have hK_meas : Measurable K := by
    unfold K
    exact measurable_const.add ((measurable_const.sub (measurable_norm.pow_const 2)).log.div_const 2)
  refine hdom.mono' (hB_meas.mul (hK_meas.pow_const 2)).aestronglyMeasurable (.of_forall fun x => ?_)
  by_cases hx : ‖x‖ < R
  · rw [B, ite_eq_left hx, one_mul, mul_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hfac : R ^ 2 - ‖x‖ ^ 2 = (R - ‖x‖) * (R + ‖x‖) := by ring
    have hlog1 := abs_log_le_const_add_rpow (t := R - ‖x‖) (L := L)
      (by linarith) (by linarith [norm_nonneg x, le_max_left R 1]) hL
    have hl1 := Real.log_le_log R_pos (show R ≤ R + ‖x‖ by linarith [norm_nonneg x])
    have hl2 := Real.log_le_log (by linarith [R_pos, norm_nonneg x])
      (show R + ‖x‖ ≤ 2 * R by linarith)
    have hlog2 : |Real.log (R + ‖x‖)| ≤ |Real.log R| + |Real.log (2 * R)| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log R), abs_nonneg (Real.log (2 * R))]
      · linarith [le_abs_self (Real.log (2 * R)), abs_nonneg (Real.log R)]
    have hK_le : |K x| ≤ C0 + 2 * (R - ‖x‖) ^ (-(1 : ℝ) / 4) := by
      unfold K
      rw [hfac, Real.log_mul (by linarith) (by linarith [R_pos, norm_nonneg x])]
      have h1 := abs_add_le κ ((Real.log (R - ‖x‖) + Real.log (R + ‖x‖)) / 2)
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
      have h2 := abs_add_le (Real.log (R - ‖x‖)) (Real.log (R + ‖x‖))
      dsimp [C0]
      linarith
    have hsq : (K x) ^ 2 ≤ (C0 + 2 * (R - ‖x‖) ^ (-(1 : ℝ) / 4)) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hK_le 2
    have hpow2 : ((R - ‖x‖) ^ (-(1 : ℝ) / 4)) ^ 2 = (R - ‖x‖) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ R - ‖x‖)]
      norm_num
    nlinarith [sq_nonneg (C0 - 2 * (R - ‖x‖) ^ (-(1 : ℝ) / 4))]
  · rw [B, ite_eq_right hx]; simp

lemma B_mul_K_integrable : Integrable (fun x : X => B x * K x) volume := by
  have hB_int : Integrable B volume := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
  have hK2 := B_mul_K_sq_integrable
  have hB_meas : Measurable B := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
  have hK_meas : Measurable K := by
    unfold K
    exact measurable_const.add ((measurable_const.sub (measurable_norm.pow_const 2)).log.div_const 2)
  have hdom : Integrable (fun x : X => B x + B x * (K x) ^ 2) volume := hB_int.add hK2
  refine hdom.mono' (hB_meas.mul hK_meas).aestronglyMeasurable (.of_forall fun x => ?_)
  by_cases hx : ‖x‖ < R
  · rw [B, ite_eq_left hx, one_mul, one_mul, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (K x - 1), sq_nonneg (K x + 1)]
  · rw [B, ite_eq_right hx]; simp

/-- Exact identity J B = ∫ x, B x * K x via DCT on ballFinitePart 3 R delta. -/
lemma JB_eq_integral_B_K : J B = ∫ x : X, B x * K x := by
  have hmeas_B : Measurable B := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
  have hmem_B : MemLp B 2 volume := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_memLp 3 2
  have hint_B : Integrable B volume := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
  have hlin_B : ∀ z : X, TfcTf000.AlphaZero.translationError B z ≤
      TfcTf000.AlphaZero.ballLayerConstant 3 * ‖z‖ := by
    rw [← ballTrial_three]
    exact TfcTf000.AlphaZero.ballTrial_translationError_linear (N := 3) (by decide)
  have hJB_cf : J B = TfcTf000.AlphaZero.criticalForm B :=
    J_eq_criticalForm hmeas_B hmem_B ⟨R, .of_forall fun x hx => by
      unfold B; rw [ite_eq_right (not_lt.mpr hx.le)]⟩ hlin_B
  have ht1 : Tendsto (fun delta : ℝ => TfcTf000.AlphaZero.renormalizedCutoffEnergy delta B)
      (𝓝[>] (0 : ℝ)) (𝓝 (J B)) := by
    rw [hJB_cf]
    exact TfcTf000.AlphaZero.renormalizedCutoffEnergy_tendsto (N := 3) (by decide)
      hmeas_B hmem_B hint_B hlin_B
  -- Express renormalizedCutoffEnergy delta B = ∫ x, B x * ballFinitePart 3 R delta x.
  have hrew : ∀ delta : ℝ, 0 < delta →
      TfcTf000.AlphaZero.renormalizedCutoffEnergy delta B =
        ∫ x : X, B x * TfcTf000.AlphaZero.ballFinitePart 3 R delta x := by
    intro delta hd
    have hpair_int : Integrable (TfcTf000.AlphaZero.pairIntegrand
        (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta) B B) (volume.prod volume) :=
      TfcTf000.AlphaZero.cutoff_pair_integrable (N := 3) hd hmeas_B hmeas_B hint_B hint_B
    have hrow : ∀ x : X,
        (∫ y : X, TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) =
          TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x := by
      intro x
      let G : X → ℝ := fun z => TfcTf000.AlphaZero.criticalCutoffKernel 3 delta z * B (x - z)
      calc
        _ = ∫ y : X, G (x - y) := by congr 1; funext y; simp [G, sub_sub_cancel]
        _ = ∫ z : X, G z := integral_sub_left_eq_self G volume x
        _ = _ := by
          unfold TfcTf000.AlphaZero.cutoffBallIntegral
          change (∫ z : X, G z) = ∫ z : X, TfcTf000.AlphaZero.cutoffBallIntegrand 3 R delta x z
          congr 1; funext z
          unfold G TfcTf000.AlphaZero.criticalCutoffKernel TfcTf000.AlphaZero.cutoffBallIntegrand B
          by_cases hc : delta < ‖z‖
          · have hm1 : z ∈ {z : X | delta < ‖z‖} := hc
            by_cases hb : ‖x - z‖ < R
            · have hm2 : z ∈ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < R} := ⟨hc, hb⟩
              rw [indicator_of_mem hm1, ite_eq_left hb, mul_one, indicator_of_mem hm2]
            · have hm2 : z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < R} := fun h => hb h.2
              rw [indicator_of_mem hm1, ite_eq_right hb, mul_zero, indicator_of_notMem hm2]
          · have hm1 : z ∉ {z : X | delta < ‖z‖} := hc
            have hm2 : z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < R} := fun h => hc h.1
            rw [indicator_of_notMem hm1, zero_mul, indicator_of_notMem hm2]
    have hFub : TfcTf000.AlphaZero.pairEnergy (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta) B B =
        ∫ x : X, B x * TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x := by
      unfold TfcTf000.AlphaZero.pairEnergy
      change (∫ z, TfcTf000.AlphaZero.pairIntegrand
        (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta) B B z ∂volume.prod volume) = _
      rw [integral_prod _ hpair_int]
      congr 1; funext x
      have heq : (fun y : X => B x * TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) =
          fun y : X => B x * (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) := by
        funext y; ring
      change (∫ y : X, B x * TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) = _
      rw [heq, integral_const_mul, hrow x]
    have hrow_int : Integrable (fun x : X => B x * TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x)
        volume := by
      have h1 := hpair_int.integral_prod_left
      refine h1.congr (.of_forall fun x => ?_)
      have heq : (fun y : X => B x * TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) =
          fun y : X => B x * (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) := by
        funext y; ring
      change (∫ y : X, B x * TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) = _
      rw [heq, integral_const_mul, hrow x]
    have hB_val : (∫ x : X, B x) = 1 := by
      have hsq : (fun x : X => (B x) ^ 2) = B := by funext x; unfold B; split_ifs <;> norm_num
      rw [← hsq]; exact area_B
    have hpt : (fun x : X => B x * TfcTf000.AlphaZero.ballFinitePart 3 R delta x) =
        fun x => (κ - Real.log (1 / delta)) * B x +
          (1 / σ) * (B x * TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x) := by
      funext x
      unfold TfcTf000.AlphaZero.ballFinitePart
      rw [firstCoefficient_three, sphereCoefficient_three]
      have hBi : TfcTf000.ballIndicator 3 R x = B x := by
        rw [← unitRadius_three]; exact congrFun ballTrial_three x
      rw [hBi]
      have hσ := σ_pos.ne'
      by_cases hx : ‖x‖ < R
      · rw [B, ite_eq_left hx]; field_simp [hσ]; ring
      · rw [B, ite_eq_right hx]; ring
    rw [hpt, integral_add (hint_B.const_mul _) (hrow_int.const_mul _),
      integral_const_mul, integral_const_mul, hB_val, ← hFub]
    unfold TfcTf000.AlphaZero.renormalizedCutoffEnergy
    have hmass : TfcTf000.massL2 B = 1 := by
      rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_massL2 (N := 3) (by decide)
    rw [firstCoefficient_three, sphereCoefficient_three, hmass]
    have hσ := σ_pos.ne'
    field_simp [hσ]
    ring
  -- Dominated convergence for ∫ x, B x * ballFinitePart 3 R delta x as delta → 0⁺.
  let bound : X → ℝ := fun x =>
    (|κ| + |Real.log (2 * R)|) * B x + B x * |Real.log (R - ‖x‖)| +
      (1 / 2) * (B x * |Real.log (R ^ 2 - ‖x‖ ^ 2)|)
  have hbound_int : Integrable bound volume :=
    ((hint_B.const_mul _).add B_mul_abs_log_R_sub_integrable).add
      (B_mul_abs_log_R2_sub_integrable.const_mul (1 / 2))
  have hmeas_bfp : ∀ᶠ delta in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x : X => B x * TfcTf000.AlphaZero.ballFinitePart 3 R delta x)
        volume := by
    filter_upwards [self_mem_nhdsWithin] with delta hd
    have hpair_int : Integrable (TfcTf000.AlphaZero.pairIntegrand
        (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta) B B) (volume.prod volume) :=
      TfcTf000.AlphaZero.cutoff_pair_integrable (N := 3) hd hmeas_B hmeas_B hint_B hint_B
    have hrow : ∀ x : X,
        (∫ y : X, TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) =
          TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x := by
      intro x
      let G : X → ℝ := fun z => TfcTf000.AlphaZero.criticalCutoffKernel 3 delta z * B (x - z)
      calc
        _ = ∫ y : X, G (x - y) := by congr 1; funext y; simp [G, sub_sub_cancel]
        _ = ∫ z : X, G z := integral_sub_left_eq_self G volume x
        _ = _ := by
          unfold TfcTf000.AlphaZero.cutoffBallIntegral
          change (∫ z : X, G z) = ∫ z : X, TfcTf000.AlphaZero.cutoffBallIntegrand 3 R delta x z
          congr 1; funext z
          unfold G TfcTf000.AlphaZero.criticalCutoffKernel TfcTf000.AlphaZero.cutoffBallIntegrand B
          by_cases hc : delta < ‖z‖
          · have hm1 : z ∈ {z : X | delta < ‖z‖} := hc
            by_cases hb : ‖x - z‖ < R
            · have hm2 : z ∈ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < R} := ⟨hc, hb⟩
              rw [indicator_of_mem hm1, ite_eq_left hb, mul_one, indicator_of_mem hm2]
            · have hm2 : z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < R} := fun h => hb h.2
              rw [indicator_of_mem hm1, ite_eq_right hb, mul_zero, indicator_of_notMem hm2]
          · have hm1 : z ∉ {z : X | delta < ‖z‖} := hc
            have hm2 : z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < R} := fun h => hc h.1
            rw [indicator_of_notMem hm1, zero_mul, indicator_of_notMem hm2]
    have hrow_int : Integrable (fun x : X => B x * TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x)
        volume := by
      refine hpair_int.integral_prod_left.congr (.of_forall fun x => ?_)
      have heq : (fun y : X => B x * TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) =
          fun y : X => B x * (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) := by
        funext y; ring
      change (∫ y : X, B x * TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) = _
      rw [heq, integral_const_mul, hrow x]
    have hpt : (fun x : X => B x * TfcTf000.AlphaZero.ballFinitePart 3 R delta x) =
        fun x => (κ - Real.log (1 / delta)) * B x +
          (1 / σ) * (B x * TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x) := by
      funext x
      unfold TfcTf000.AlphaZero.ballFinitePart
      rw [firstCoefficient_three, sphereCoefficient_three]
      have hBi : TfcTf000.ballIndicator 3 R x = B x := by
        rw [← unitRadius_three]; exact congrFun ballTrial_three x
      rw [hBi]
      have hσ := σ_pos.ne'
      by_cases hx : ‖x‖ < R
      · rw [B, ite_eq_left hx]; field_simp [hσ]; ring
      · rw [B, ite_eq_right hx]; ring
    rw [hpt]
    exact ((hint_B.const_mul _).add (hrow_int.const_mul _)).aestronglyMeasurable
  have hbound_bfp : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume,
      ‖B x * TfcTf000.AlphaZero.ballFinitePart 3 R delta x‖ ≤ bound x := by
    have hsmall : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < R :=
      (gt_mem_nhds R_pos).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall] with delta hd hdR
    refine .of_forall fun x => ?_
    by_cases hx : ‖x‖ < R
    · rw [B, ite_eq_left hx, one_mul, Real.norm_eq_abs]
      dsimp [bound]
      rw [B, ite_eq_left hx, mul_one, one_mul, one_mul]
      by_cases hclear : delta < R - ‖x‖
      · rw [TfcTf000.AlphaZero.ballFinitePart_interior (N := 3) (by decide) R_pos hd hx hclear,
          firstCoefficient_three]
        have h1 := abs_add_le κ (Real.log (R ^ 2 - ‖x‖ ^ 2) / 2)
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
        have h2 : 0 ≤ |Real.log (2 * R)| := abs_nonneg _
        have h3 : 0 ≤ |Real.log (R - ‖x‖)| := abs_nonneg _
        linarith
      · have hge : R - ‖x‖ ≤ delta := not_lt.mp hclear
        -- Lower bound: cutoffBallIntegral ≥ 0 ⇒ ballFinitePart ≥ κ + log delta ≥ κ + log(R - ‖x‖).
        -- Upper bound: cutoffBallIntegral ≤ cutoffBallIntegral 3 (2*R) delta 0 = σ*(log(2*R) - log delta)
        --   ⇒ ballFinitePart ≤ κ + log(2*R).
        have hBi : TfcTf000.ballIndicator 3 R x = 1 := by
          rw [← unitRadius_three]
          change TfcTf000.AlphaZero.ballTrial 3 x = 1
          rw [ballTrial_three, B, ite_eq_left hx]
        have hbfp : TfcTf000.AlphaZero.ballFinitePart 3 R delta x =
            κ + (TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x -
              σ * Real.log (1 / delta)) / σ := by
          unfold TfcTf000.AlphaZero.ballFinitePart
          rw [firstCoefficient_three, sphereCoefficient_three, hBi, mul_one, mul_one]
        have hnn : 0 ≤ TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x := by
          unfold TfcTf000.AlphaZero.cutoffBallIntegral
          apply integral_nonneg; intro z
          unfold TfcTf000.AlphaZero.cutoffBallIntegrand
          exact indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) z
        have hup : TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x ≤
            σ * (Real.log (2 * R) - Real.log delta) := by
          have h0lt : ‖(0 : X)‖ < 2 * R := by rw [norm_zero]; linarith [R_pos]
          have hcl2 : delta < 2 * R - ‖(0 : X)‖ := by rw [norm_zero, sub_zero]; linarith [R_pos]
          have hbig := TfcTf000.AlphaZero.cutoffBallIntegral_exact (N := 3) (by decide)
            (by linarith [R_pos] : 0 < 2 * R) hd h0lt hcl2
          have hbig_val : TfcTf000.AlphaZero.cutoffBallIntegral 3 (2 * R) delta 0 =
              σ * (Real.log (2 * R) - Real.log delta) := by
            rw [hbig, sphereCoefficient_three, norm_zero, zero_pow (by decide), sub_zero,
              Real.log_pow]
            push_cast; ring
          rw [← hbig_val]
          unfold TfcTf000.AlphaZero.cutoffBallIntegral
          refine integral_mono (TfcTf000.AlphaZero.cutoffBallIntegrand_integrable hd x)
            (TfcTf000.AlphaZero.cutoffBallIntegrand_integrable hd 0) fun z => ?_
          unfold TfcTf000.AlphaZero.cutoffBallIntegrand
          by_cases hz : delta < ‖z‖ ∧ ‖x - z‖ < R
          · have hm1 : z ∈ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < R} := hz
            have hz2R : ‖(0 : X) - z‖ < 2 * R := by
              rw [zero_sub, norm_neg]
              have htri : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
                calc ‖z‖ = ‖x - (x - z)‖ := by congr 1; abel
                _ ≤ _ := norm_sub_le _ _
              linarith
            have hm2 : z ∈ {z : X | delta < ‖z‖ ∧ ‖(0 : X) - z‖ < 2 * R} := ⟨hz.1, hz2R⟩
            rw [indicator_of_mem hm1, indicator_of_mem hm2]
          · have hm1 : z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < R} := hz
            rw [indicator_of_notMem hm1]
            exact indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) z
        have hlo_val : Real.log (R - ‖x‖) ≤
            (TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x - σ * Real.log (1 / delta)) / σ := by
          rw [one_div, Real.log_inv]
          have h1 : Real.log (R - ‖x‖) ≤ Real.log delta := Real.log_le_log (by linarith) hge
          have hσ := σ_pos
          rw [le_div_iff₀ hσ]
          nlinarith
        have hup_val : (TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x -
            σ * Real.log (1 / delta)) / σ ≤ Real.log (2 * R) := by
          rw [one_div, Real.log_inv]
          have hσ := σ_pos
          rw [div_le_iff₀ hσ]
          linarith
        have hdiff_abs : |(TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x -
            σ * Real.log (1 / delta)) / σ| ≤ |Real.log (2 * R)| + |Real.log (R - ‖x‖)| := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le (Real.log (R - ‖x‖)), abs_nonneg (Real.log (2 * R))]
          · linarith [le_abs_self (Real.log (2 * R)), abs_nonneg (Real.log (R - ‖x‖))]
        rw [hbfp]
        have h1 := abs_add_le κ ((TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x -
          σ * Real.log (1 / delta)) / σ)
        have h2 : 0 ≤ (1 / 2) * |Real.log (R ^ 2 - ‖x‖ ^ 2)| := by positivity
        linarith
    · rw [B, ite_eq_right hx]
      dsimp [bound]
      rw [B, ite_eq_right hx]
      simp
  have hpoint : ∀ᵐ x ∂volume, Tendsto
      (fun delta : ℝ => B x * TfcTf000.AlphaZero.ballFinitePart 3 R delta x)
      (𝓝[>] (0 : ℝ)) (𝓝 (B x * K x)) := by
    refine .of_forall fun x => ?_
    by_cases hx : ‖x‖ < R
    · have hsmall : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < R - ‖x‖ :=
        (gt_mem_nhds (sub_pos.mpr hx)).filter_mono nhdsWithin_le_nhds
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin, hsmall] with delta hd hclear
      rw [TfcTf000.AlphaZero.ballFinitePart_interior (N := 3) (by decide) R_pos hd hx hclear,
        firstCoefficient_three]
      rfl
    · rw [B, ite_eq_right hx]
      simp
  have ht2 := tendsto_integral_filter_of_dominated_convergence bound hmeas_bfp hbound_bfp
    hbound_int hpoint
  have ht1' : Tendsto (fun delta : ℝ => ∫ x : X, B x * TfcTf000.AlphaZero.ballFinitePart 3 R delta x)
      (𝓝[>] (0 : ℝ)) (𝓝 (J B)) := by
    apply ht1.congr'
    filter_upwards [self_mem_nhdsWithin] with delta hd
    exact hrew delta hd
  exact tendsto_nhds_unique ht1' ht2

lemma Q_integrable : Integrable Q volume := by
  have hB_int : Integrable B volume := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
  have heq : Q = fun x => B x * K x - J B * B x := by funext x; unfold Q; ring
  rw [heq]
  exact B_mul_K_integrable.sub (hB_int.const_mul (J B))

lemma Q_sq_integrable : Integrable (fun x : X => (Q x) ^ 2) volume := by
  have hB_int : Integrable B volume := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
  have heq : (fun x : X => (Q x) ^ 2) = fun x =>
      B x * (K x) ^ 2 - 2 * J B * (B x * K x) + (J B) ^ 2 * B x := by
    funext x; unfold Q
    have hB2 : (B x) ^ 2 = B x := by unfold B; split_ifs <;> norm_num
    calc
      (B x * (K x - J B)) ^ 2 = (B x) ^ 2 * (K x - J B) ^ 2 := by ring
      _ = B x * (K x - J B) ^ 2 := by rw [hB2]
      _ = _ := by ring
  rw [heq]
  exact (B_mul_K_sq_integrable.sub (B_mul_K_integrable.const_mul _)).add (hB_int.const_mul _)

lemma Q_memLp : MemLp Q 2 volume := by
  have hB_meas : Measurable B := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
  have hK_meas : Measurable K := by
    unfold K
    exact measurable_const.add ((measurable_const.sub (measurable_norm.pow_const 2)).log.div_const 2)
  exact (memLp_two_iff_integrable_sq (hB_meas.mul (hK_meas.sub measurable_const)).aestronglyMeasurable).mpr
    Q_sq_integrable

lemma integral_Q_eq_zero : (∫ x : X, Q x) = 0 := by
  have hB_int : Integrable B volume := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
  have hB_val : (∫ x : X, B x) = 1 := by
    have hsq : (fun x : X => (B x) ^ 2) = B := by funext x; unfold B; split_ifs <;> norm_num
    rw [← hsq]; exact area_B
  have heq : Q = fun x => B x * K x - J B * B x := by funext x; unfold Q; ring
  rw [heq, integral_sub B_mul_K_integrable (hB_int.const_mul (J B)),
    integral_const_mul, hB_val, mul_one, JB_eq_integral_B_K, sub_self]

/-- Goal 2: c = area Q > 0 because K is strictly decreasing in ‖x‖ on ball 0 R. -/
lemma c_pos : 0 < c := by
  unfold c area
  apply lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
  intro hzero
  have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) Q_sq_integrable).mp hzero.symm
  -- On ball 0 (R/4), K x ≥ κ + log(15 R^2/16)/2; on {R/2 < ‖x‖ < 3R/4}, K x ≤ κ + log(3 R^2/4)/2.
  let U1 : Set X := Metric.ball (0 : X) (R / 4)
  let U2 : Set X := Metric.ball (0 : X) (3 * R / 4) \ Metric.closedBall (0 : X) (R / 2)
  have hU1_open : IsOpen U1 := isOpen_ball
  have hU2_open : IsOpen U2 := isOpen_ball.sdiff isClosed_closedBall
  have hU1_ne : U1.Nonempty := ⟨0, Metric.mem_ball_self (by linarith [R_pos])⟩
  have hU2_ne : U2.Nonempty := by
    let e0 : X := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    refine ⟨((5 / 8 : ℝ) * R) • e0, ?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right, norm_smul, show ‖e0‖ = 1 by simp [e0],
        mul_one, Real.norm_of_nonneg (by linarith [R_pos] : (0 : ℝ) ≤ (5 / 8) * R)]
      linarith [R_pos]
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, show ‖e0‖ = 1 by simp [e0],
        mul_one, Real.norm_of_nonneg (by linarith [R_pos] : (0 : ℝ) ≤ (5 / 8) * R), not_le]
      linarith [R_pos]
  have hU1_pos : (volume : Measure X) U1 ≠ 0 := (hU1_open.measure_pos volume hU1_ne).ne'
  have hU2_pos : (volume : Measure X) U2 ≠ 0 := (hU2_open.measure_pos volume hU2_ne).ne'
  have h0' : ∀ᵐ x ∂(volume : Measure X), (Q x) ^ 2 = 0 := h0
  rw [ae_iff] at h0'
  have h1_ex : ∃ x ∈ U1, (Q x) ^ 2 = 0 := by
    by_contra hall
    push Not at hall
    have hsub : U1 ⊆ {x : X | ¬(Q x) ^ 2 = 0} := fun x hx => hall x hx
    have hle := measure_mono (μ := (volume : Measure X)) hsub
    exact hU1_pos (le_antisymm (hle.trans h0'.le) (by simp))
  have h2_ex : ∃ x ∈ U2, (Q x) ^ 2 = 0 := by
    by_contra hall
    push Not at hall
    have hsub : U2 ⊆ {x : X | ¬(Q x) ^ 2 = 0} := fun x hx => hall x hx
    have hle := measure_mono (μ := (volume : Measure X)) hsub
    exact hU2_pos (le_antisymm (hle.trans h0'.le) (by simp))
  obtain ⟨x1, hx1, hq1⟩ := h1_ex
  obtain ⟨x2, hx2, hq2⟩ := h2_ex
  have hn1 : ‖x1‖ < R / 4 := by simpa [U1, Metric.mem_ball] using hx1
  have hn2_hi : ‖x2‖ < 3 * R / 4 := by simpa [Metric.mem_ball] using hx2.1
  have hn2_lo : R / 2 < ‖x2‖ := by simpa [Metric.mem_closedBall] using hx2.2
  have hK1 : K x1 = J B := by
    have hB1 : B x1 = 1 := by unfold B; exact ite_eq_left (by linarith [R_pos])
    have hq : Q x1 = 0 := sq_eq_zero_iff.mp hq1
    unfold Q at hq; rw [hB1, one_mul] at hq; linarith
  have hK2 : K x2 = J B := by
    have hB2 : B x2 = 1 := by unfold B; exact ite_eq_left (by linarith [R_pos])
    have hq : Q x2 = 0 := sq_eq_zero_iff.mp hq2
    unfold Q at hq; rw [hB2, one_mul] at hq; linarith
  have hlt : R ^ 2 - ‖x2‖ ^ 2 < R ^ 2 - ‖x1‖ ^ 2 := by nlinarith [norm_nonneg x1, norm_nonneg x2]
  have hpos2 : 0 < R ^ 2 - ‖x2‖ ^ 2 := by nlinarith [R_pos, norm_nonneg x2]
  have hlog_lt := Real.log_lt_log hpos2 hlt
  have hK_lt : K x2 < K x1 := by unfold K; linarith
  linarith

/-- Smooth compactly supported unit-integral bump inside {0 < ‖x‖ < R}. -/
lemma exists_smooth_unit_bump :
    ∃ η : X → ℝ, (∀ k : ℕ, ContDiff ℝ k η) ∧ HasCompactSupport η ∧
      tsupport η ⊆ {x : X | 0 < ‖x‖ ∧ ‖x‖ < R} ∧ (∫ x : X, η x) = 1 := by
  let e0 : X := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let p : X := (R / 2) • e0
  have hp_norm : ‖p‖ = R / 2 := by
    rw [norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one, Real.norm_of_nonneg (by linarith [R_pos])]
  let b : ContDiffBump p := ⟨R / 8, R / 4, by linarith [R_pos], by linarith [R_pos]⟩
  have hb_int : Integrable b volume := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hb_pos : 0 < ∫ x : X, b x := b.integral_pos
  refine ⟨fun x => (∫ y : X, b y)⁻¹ * b x, ?_, ?_, ?_, ?_⟩
  · intro k; exact contDiff_const.mul (b.contDiff.of_le (WithTop.coe_le_coe.mpr le_top))
  · exact b.hasCompactSupport.mul_left
  · intro x hx
    have hx_sub : x ∈ tsupport b := tsupport_mul_subset_right hx
    rw [b.tsupport_eq] at hx_sub
    have hdist : ‖x - p‖ ≤ R / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_sub
    have hlo : 0 < ‖x‖ := by
      have := norm_sub_norm_le p x; rw [norm_sub_rev] at this; linarith [R_pos]
    have hhi : ‖x‖ < R := by
      have := norm_le_norm_add_norm_sub' x p; linarith [R_pos]
    exact ⟨hlo, hhi⟩
  · rw [integral_const_mul, inv_mul_cancel₀ hb_pos.ne']

/-- Smooth annulus cutoff approximating Q in L2 with zero mean. -/
lemma exists_smooth_test_approx_Q {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : X → ℝ, (∀ k : ℕ, ContDiff ℝ k h) ∧ HasCompactSupport h ∧
      tsupport h ⊆ {x : X | 0 < ‖x‖ ∧ ‖x‖ < R} ∧
      (∫ x : X, h x) = 0 ∧ (∫ x : X, (h x - Q x) ^ 2) < δ ^ 2 := by
  obtain ⟨η, hη_cd, hη_cs, hη_supp, hη_int1⟩ := exists_smooth_unit_bump
  have hη_mem : MemLp η 2 volume := smooth_test_memLp hη_cd hη_cs
  have hη_sq_int : Integrable (fun x : X => (η x) ^ 2) volume := hη_mem.integrable_sq
  -- Build smooth radial cutoff χ n x = f_lo n (‖x‖^2) * f_hi n (‖x‖^2) on {0 < ‖x‖ < R}.
  -- Using ‖x‖^2 avoids the norm singularity at 0 completely (x ↦ ‖x‖^2 is smooth everywhere!).
  let ε : ℕ → ℝ := fun n => R ^ 2 / (4 * ((n : ℝ) + 2))
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by
    dsimp [ε]; have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact div_pos (pow_pos R_pos 2) (by positivity)
  have hε_lt : ∀ n : ℕ, 2 * ε n < R ^ 2 - 2 * ε n := fun n => by
    dsimp [ε]
    have hR2 : 0 < R ^ 2 := pow_pos R_pos 2
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden : (0 : ℝ) < 4 * ((n : ℝ) + 2) := by positivity
    rw [show 2 * (R ^ 2 / (4 * ((n : ℝ) + 2))) < R ^ 2 - 2 * (R ^ 2 / (4 * ((n : ℝ) + 2))) ↔
      4 * (R ^ 2 / (4 * ((n : ℝ) + 2))) < R ^ 2 by constructor <;> intro h <;> linarith]
    rw [show 4 * (R ^ 2 / (4 * ((n : ℝ) + 2))) = R ^ 2 / ((n : ℝ) + 2) by field_simp]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  let χ : ℕ → X → ℝ := fun n x =>
    Real.smoothTransition ((‖x‖ ^ 2 - ε n) / ε n) *
      Real.smoothTransition ((R ^ 2 - ε n - ‖x‖ ^ 2) / ε n)
  let h0 : ℕ → X → ℝ := fun n x => χ n x * (K x - J B)
  have hnorm_sq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : X => ‖x‖ ^ 2) := by
    have heq : (fun x : X => ‖x‖ ^ 2) = fun x : X => inner ℝ x x := by
      funext x; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  have hχ_cd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (χ n) := by
    intro n
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : X => (‖x‖ ^ 2 - ε n) / ε n) :=
      (hnorm_sq_cd.sub contDiff_const).div_const _
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : X => (R ^ 2 - ε n - ‖x‖ ^ 2) / ε n) :=
      (contDiff_const.sub hnorm_sq_cd).div_const _
    exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)
  have hχ_bounds : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1 := fun n x => by
    dsimp [χ]
    have h1 := Real.smoothTransition.nonneg ((‖x‖ ^ 2 - ε n) / ε n)
    have h2 := Real.smoothTransition.le_one ((‖x‖ ^ 2 - ε n) / ε n)
    have h3 := Real.smoothTransition.nonneg ((R ^ 2 - ε n - ‖x‖ ^ 2) / ε n)
    have h4 := Real.smoothTransition.le_one ((R ^ 2 - ε n - ‖x‖ ^ 2) / ε n)
    exact ⟨mul_nonneg h1 h3, by nlinarith⟩
  have hχ_zero_outside : ∀ n x, (‖x‖ ^ 2 ≤ ε n ∨ R ^ 2 - ε n ≤ ‖x‖ ^ 2) → χ n x = 0 := by
    intro n x hx
    dsimp [χ]
    rcases hx with hlo | hhi
    · have hle : (‖x‖ ^ 2 - ε n) / ε n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (hε_pos n).le
      rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]
    · have hle : (R ^ 2 - ε n - ‖x‖ ^ 2) / ε n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (hε_pos n).le
      rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]
  have hχ_one_inside : ∀ n x, 2 * ε n ≤ ‖x‖ ^ 2 → ‖x‖ ^ 2 ≤ R ^ 2 - 2 * ε n → χ n x = 1 := by
    intro n x hlo hhi
    dsimp [χ]
    have h1 : 1 ≤ (‖x‖ ^ 2 - ε n) / ε n := (one_le_div (hε_pos n)).mpr (by linarith)
    have h2 : 1 ≤ (R ^ 2 - ε n - ‖x‖ ^ 2) / ε n := (one_le_div (hε_pos n)).mpr (by linarith)
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
  have hχ_supp : ∀ n : ℕ, tsupport (χ n) ⊆ {x : X | ε n ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ R ^ 2 - ε n} := by
    intro n
    have hclosed : IsClosed {x : X | ε n ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ R ^ 2 - ε n} :=
      (isClosed_le continuous_const (continuous_norm.pow 2)).inter
        (isClosed_le (continuous_norm.pow 2) continuous_const)
    refine closure_minimal (fun x hx => ?_) hclosed
    by_contra hnot
    have hor : ‖x‖ ^ 2 ≤ ε n ∨ R ^ 2 - ε n ≤ ‖x‖ ^ 2 := by
      by_cases h1 : ε n ≤ ‖x‖ ^ 2
      · right; linarith [show ¬‖x‖ ^ 2 ≤ R ^ 2 - ε n from fun h2 => hnot ⟨h1, h2⟩]
      · left; linarith
    exact hx (hχ_zero_outside n x hor)
  have hh0_cd : ∀ n : ℕ, ∀ k : ℕ, ContDiff ℝ k (h0 n) := by
    intro n k
    have htop : ContDiff ℝ (⊤ : ℕ∞) (h0 n) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : ‖x‖ ^ 2 < R ^ 2 - ε n / 2
      · have hopen : IsOpen {y : X | ‖y‖ ^ 2 < R ^ 2 - ε n / 2} :=
          isOpen_lt (continuous_norm.pow 2) continuous_const
        have hK_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : X => K y - J B) x := by
          have hsub_pos : R ^ 2 - ‖x‖ ^ 2 ≠ 0 := by linarith [hε_pos n]
          have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : X => R ^ 2 - ‖y‖ ^ 2) x :=
            contDiffAt_const.sub hnorm_sq_cd.contDiffAt
          have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : X => Real.log (R ^ 2 - ‖y‖ ^ 2)) x :=
            harg.log hsub_pos
          exact (contDiffAt_const.add (hlog.div_const 2)).sub contDiffAt_const
        exact (hχ_cd n).contDiffAt.mul hK_cd
      · have hopen : IsOpen {y : X | R ^ 2 - ε n < ‖y‖ ^ 2} :=
          isOpen_lt continuous_const (continuous_norm.pow 2)
        have hx_in : x ∈ {y : X | R ^ 2 - ε n < ‖y‖ ^ 2} := by
          change R ^ 2 - ε n < ‖x‖ ^ 2
          linarith [hε_pos n]
        have hzero : h0 n =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hx_in] with y hy
          dsimp [h0]
          rw [hχ_zero_outside n y (Or.inr (le_of_lt hy)), zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hzero
    exact htop.of_le (by simp)
  have hh0_supp : ∀ n : ℕ, tsupport (h0 n) ⊆ {x : X | 0 < ‖x‖ ∧ ‖x‖ < R} := by
    intro n x hx
    have hxχ : x ∈ tsupport (χ n) := tsupport_mul_subset_left hx
    have hin : ε n ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ R ^ 2 - ε n := hχ_supp n hxχ
    have hpos : 0 < ‖x‖ := by
      by_contra h0n
      have h0eq : ‖x‖ = 0 := le_antisymm (not_lt.mp h0n) (norm_nonneg x)
      rw [h0eq, zero_pow (by decide)] at hin
      linarith [hε_pos n, hin.1]
    have hlt : ‖x‖ < R := by
      have : ‖x‖ ^ 2 < R ^ 2 := by linarith [hε_pos n, hin.2]
      nlinarith [R_pos, norm_nonneg x]
    exact ⟨hpos, hlt⟩
  have hh0_cs : ∀ n : ℕ, HasCompactSupport (h0 n) := by
    intro n
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) R) fun x hx => ?_
    have := (hh0_supp n (subset_tsupport (h0 n) hx)).2
    simpa [Metric.mem_closedBall] using this.le
  have hh0_eq_Q : ∀ n x, h0 n x = χ n x * Q x := by
    intro n x
    dsimp [h0]; unfold Q
    by_cases hx : ‖x‖ < R
    · rw [B, ite_eq_left hx, one_mul]
    · have hge : R ^ 2 - ε n ≤ ‖x‖ ^ 2 := by
        have : R ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [R_pos, not_lt.mp hx]
        linarith [hε_pos n]
      rw [hχ_zero_outside n x (Or.inr hge), zero_mul, zero_mul]
  -- By DCT, ∫ h0 n → ∫ Q = 0 and ∫ (h0 n - Q)^2 → 0!
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    dsimp [ε]
    have hden : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop hden
  have hχ_tendsto : ∀ᵐ x ∂(volume : Measure X), ‖x‖ < R → Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    filter_upwards [volume.ae_ne (0 : X)] with x hx0 hxR
    have hn2_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
    have hgap : 0 < R ^ 2 - ‖x‖ ^ 2 := by nlinarith [R_pos, norm_nonneg x]
    have h2ε_zero : Tendsto (fun n => 2 * ε n) atTop (𝓝 0) := by
      simpa using hε_zero.const_mul 2
    have hsmall : ∀ᶠ n in atTop, 2 * ε n < min (‖x‖ ^ 2) (R ^ 2 - ‖x‖ ^ 2) :=
      h2ε_zero.eventually (gt_mem_nhds (lt_min hn2_pos hgap))
    apply tendsto_const_nhds.congr'
    filter_upwards [hsmall] with n hn
    have hlo : 2 * ε n ≤ ‖x‖ ^ 2 := (hn.trans_le (min_le_left _ _)).le
    have hhi : ‖x‖ ^ 2 ≤ R ^ 2 - 2 * ε n := by
      have := hn.trans_le (min_le_right _ _); linarith
    exact (hχ_one_inside n x hlo hhi).symm
  have hmean_zero : Tendsto (fun n => ∫ x : X, h0 n x) atTop (𝓝 0) := by
    rw [← integral_Q_eq_zero]
    refine tendsto_integral_of_dominated_convergence (fun x => |Q x|)
      (fun n => (hh0_cd n 0).continuous.aestronglyMeasurable) Q_integrable.abs
      (fun n => .of_forall fun x => ?_) ?_
    · rw [hh0_eq_Q n x, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bounds n x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ_bounds n x).2
    · filter_upwards [hχ_tendsto] with x hx
      by_cases hR : ‖x‖ < R
      · simpa [hh0_eq_Q] using (hx hR).mul_const (Q x)
      · have hQ0 : Q x = 0 := by unfold Q B; rw [ite_eq_right hR, zero_mul]
        simp [hh0_eq_Q, hQ0]
  have hL2_zero : Tendsto (fun n => ∫ x : X, (h0 n x - Q x) ^ 2) atTop (𝓝 0) := by
    have hzero_int : (∫ x : X, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← hzero_int]
    refine tendsto_integral_of_dominated_convergence (fun x => (Q x) ^ 2)
      (fun n => (((hh0_cd n 0).continuous.aestronglyMeasurable.sub
        Q_memLp.aestronglyMeasurable).pow 2)) Q_sq_integrable
      (fun n => .of_forall fun x => ?_) ?_
    · rw [hh0_eq_Q n x, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        show χ n x * Q x - Q x = (χ n x - 1) * Q x by ring, mul_pow]
      have hle : (χ n x - 1) ^ 2 ≤ 1 := by
        have hb := hχ_bounds n x; nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) hle
    · filter_upwards [hχ_tendsto] with x hx
      by_cases hR : ‖x‖ < R
      · have h1 : Tendsto (fun n => (χ n x * Q x - Q x) ^ 2) atTop (𝓝 ((1 * Q x - Q x) ^ 2)) :=
          (((hx hR).mul_const (Q x)).sub_const (Q x)).pow 2
        simpa [hh0_eq_Q] using h1
      · have hQ0 : Q x = 0 := by unfold Q B; rw [ite_eq_right hR, zero_mul]
        simp [hh0_eq_Q, hQ0]
  -- Define h n x = h0 n x - (∫ h0 n) * η x; its L2 error to Q tends to 0!
  let m : ℕ → ℝ := fun n => ∫ x : X, h0 n x
  have htot_zero : Tendsto (fun n => 2 * (∫ x : X, (h0 n x - Q x) ^ 2) +
      2 * (m n) ^ 2 * area η) atTop (𝓝 0) := by
    have h1 := hL2_zero.const_mul 2
    have h2 := ((hmean_zero.pow 2).const_mul 2).mul_const (area η)
    simpa using h1.add h2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htot_zero.eventually (gt_mem_nhds (pow_pos hδ 2)))
  let h : X → ℝ := fun x => h0 N x - m N * η x
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; exact (hh0_cd N k).sub (contDiff_const.mul (hη_cd k))
  · exact (hh0_cs N).sub hη_cs.mul_left
  · intro x hx
    have hsub : tsupport h ⊆ tsupport (h0 N) ∪ tsupport (fun y => m N * η y) :=
      tsupport_sub (f := h0 N) (g := fun y => m N * η y)
    rcases hsub hx with h1 | h2
    · exact hh0_supp N h1
    · exact hη_supp (tsupport_mul_subset_right h2)
  · have hh0_int : Integrable (h0 N) volume :=
      (hh0_cd N 0).continuous.integrable_of_hasCompactSupport (hh0_cs N)
    have hη_int : Integrable η volume :=
      (hη_cd 0).continuous.integrable_of_hasCompactSupport hη_cs
    dsimp [h]
    rw [integral_sub hh0_int (hη_int.const_mul (m N)), integral_const_mul, hη_int1, mul_one]
    dsimp [m]; ring
  · have hh0_mem : MemLp (h0 N) 2 volume := smooth_test_memLp (hh0_cd N) (hh0_cs N)
    have h1_int : Integrable (fun x : X => (h0 N x - Q x) ^ 2) volume :=
      (hh0_mem.sub Q_memLp).integrable_sq
    have h2_int : Integrable (fun x : X => (h x - Q x) ^ 2) volume :=
      ((hh0_mem.sub (hη_mem.const_mul (m N))).sub Q_memLp).integrable_sq
    have hle : (∫ x : X, (h x - Q x) ^ 2) ≤
        2 * (∫ x : X, (h0 N x - Q x) ^ 2) + 2 * (m N) ^ 2 * area η := by
      have hdom : Integrable (fun x : X => 2 * (h0 N x - Q x) ^ 2 +
          (2 * (m N) ^ 2) * (η x) ^ 2) volume :=
        (h1_int.const_mul 2).add (hη_sq_int.const_mul _)
      calc
        _ ≤ ∫ x : X, (2 * (h0 N x - Q x) ^ 2 + (2 * (m N) ^ 2) * (η x) ^ 2) := by
          refine integral_mono h2_int hdom fun x => ?_
          dsimp [h]
          nlinarith [sq_nonneg ((h0 N x - Q x) + m N * η x)]
        _ = 2 * (∫ x : X, (h0 N x - Q x) ^ 2) + 2 * (m N) ^ 2 * area η := by
          rw [integral_add (h1_int.const_mul 2) (hη_sq_int.const_mul _),
            integral_const_mul, integral_const_mul]
          rfl
    exact hle.trans_lt (hN N le_rfl)

/-- Upper bound BddAbove for {a | ∃ f, A f ∧ a = F s f} when s > 0, via coercivity. -/
lemma S_bddAbove {s : ℝ} (hs : 0 < s) : BddAbove {a : ℝ | ∃ f, A f ∧ a = F s f} := by
  refine ⟨κ + 1 / σ + 2 + 16 / s, ?_⟩
  rintro a ⟨g, hgA, rfl⟩
  have hcoerc := Tf093E.coercive hgA κ hs
  have hMnn : 0 ≤ Tf093E.M g := integral_nonneg fun _ => sq_nonneg _
  have hHnn : 0 ≤ (Tf093E.H g).toReal / (2 * Tf093E.σ) :=
    div_nonneg ENNReal.toReal_nonneg (by unfold Tf093E.σ; positivity)
  change Tf093E.J κ g - s * Tf093E.M g / 2 ≤ κ + 1 / Tf093E.σ + 2 + 16 / s
  linarith only [hcoerc, hHnn, mul_nonneg (show 0 ≤ s / 4 by linarith) hMnn]

/-- Goal 4: ∀ e > 0, ∀ᶠ s in atTop, 2 * c - e < s * (S s - J B). -/
theorem sharp_lower_bound {e : ℝ} (he : 0 < e) :
    ∀ᶠ s : ℝ in atTop, 2 * c - e < s * (S s - J B) := by
  have hc : 0 < c := c_pos
  have hsqc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  -- Pick δ > 0 small enough that δ < √c and 2 * (c - δ * √c)^2 / (√c + δ)^2 > 2 * c - e.
  have hlim_δ : Tendsto (fun δ : ℝ => 2 * (c - δ * Real.sqrt c) ^ 2 / (Real.sqrt c + δ) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * c)) := by
    have hnum : Tendsto (fun δ : ℝ => 2 * (c - δ * Real.sqrt c) ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (2 * (c - 0 * Real.sqrt c) ^ 2)) :=
      (((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (Real.sqrt c)).const_sub c |>.pow 2).const_mul 2
    have hden : Tendsto (fun δ : ℝ => (Real.sqrt c + δ) ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 ((Real.sqrt c + 0) ^ 2)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).const_add (Real.sqrt c)).pow 2
    have hden0 : (Real.sqrt c + 0) ^ 2 ≠ 0 := by simp [hsqc.ne']
    have hq := hnum.div hden hden0
    convert hq using 1
    simp only [zero_mul, sub_zero, add_zero, Real.sq_sqrt hc.le]
    field_simp [hc.ne']
  have hev_δ : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      δ < Real.sqrt c ∧ 2 * c - e < 2 * (c - δ * Real.sqrt c) ^ 2 / (Real.sqrt c + δ) ^ 2 := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < Real.sqrt c :=
      (gt_mem_nhds hsqc).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        2 * c - e < 2 * (c - δ * Real.sqrt c) ^ 2 / (Real.sqrt c + δ) ^ 2 :=
      hlim_δ.eventually (lt_mem_nhds (by linarith))
    exact h1.and h2
  obtain ⟨δ, ⟨hδ_lt, hδ_good⟩, hδ_pos⟩ := (hev_δ.and self_mem_nhdsWithin).exists
  obtain ⟨h, hh_cd, hh_cs, hh_supp, hh_mean, hh_err⟩ := exists_smooth_test_approx_Q hδ_pos
  have hh_mem : MemLp h 2 volume := smooth_test_memLp hh_cd hh_cs
  have hAh_nn : 0 ≤ area h := integral_nonneg fun _ => sq_nonneg _
  -- Compute L = BJ B h = ∫ h * K = ∫ h * Q!
  set L := BJ B h
  have hL_eq : L = ∫ x : X, h x * Q x := by
    rw [show L = ∫ x : X, h x * K x from BJ_B_h_eq_integral hh_cd hh_cs hh_supp hh_mean]
    have hpt : (fun x : X => h x * Q x) = fun x => h x * K x - J B * h x := by
      funext x; unfold Q
      have hBh := smooth_test_mul_B hh_supp x
      calc
        h x * (B x * (K x - J B)) = (B x * h x) * (K x - J B) := by ring
        _ = h x * (K x - J B) := by rw [hBh]
        _ = h x * K x - J B * h x := by ring
    have hK_int : Integrable (fun x : X => h x * K x) volume := by
      have hQ_h : Integrable (fun x : X => h x * Q x) volume := hh_mem.integrable_mul Q_memLp
      have hh_int : Integrable h volume := smooth_test_integrable hh_cd hh_cs
      refine (hQ_h.add (hh_int.const_mul (J B))).congr (.of_forall fun x => ?_)
      have hx := congrFun hpt x
      change h x * Q x = h x * K x - J B * h x at hx
      change h x * Q x + J B * h x = h x * K x
      linarith
    rw [hpt, integral_sub hK_int ((smooth_test_integrable hh_cd hh_cs).const_mul (J B)),
      integral_const_mul, hh_mean, mul_zero, sub_zero]
  -- Cauchy-Schwarz bounds: |∫ (h - Q) * Q| ≤ δ * √c and √(area h) ≤ √c + δ.
  have hCS_err : |∫ x : X, (h x - Q x) * Q x| ≤ δ * Real.sqrt c := by
    have hdiff_mem : MemLp (fun x => h x - Q x) 2 volume := hh_mem.sub Q_memLp
    have h1 : Integrable (fun x : X => (h x - Q x) * Q x) volume :=
      hdiff_mem.integrable_mul Q_memLp
    have h2 : Integrable (fun x : X => (h x - Q x) ^ 2) volume := hdiff_mem.integrable_sq
    -- Elementary quadratic discriminant Cauchy-Schwarz: for all t > 0,
    -- 2 * |∫ u * v| ≤ t * ∫ u^2 + t⁻¹ * ∫ v^2!
    set t := Real.sqrt c / δ
    have ht : 0 < t := div_pos hsqc hδ_pos
    have hquad : ∀ sgn : ℝ, sgn ^ 2 = 1 →
        0 ≤ ∫ x : X, (Real.sqrt t * (h x - Q x) + sgn * (Real.sqrt t)⁻¹ * Q x) ^ 2 :=
      fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hexpand : ∀ sgn : ℝ, sgn ^ 2 = 1 →
        (∫ x : X, (Real.sqrt t * (h x - Q x) + sgn * (Real.sqrt t)⁻¹ * Q x) ^ 2) =
          t * (∫ x : X, (h x - Q x) ^ 2) + 2 * sgn * (∫ x : X, (h x - Q x) * Q x) +
            t⁻¹ * c := by
      intro sgn hsgn
      have hsqt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
      have hsqti : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hsqt]
      have hpt : (fun x : X => (Real.sqrt t * (h x - Q x) + sgn * (Real.sqrt t)⁻¹ * Q x) ^ 2) =
          fun x => t * (h x - Q x) ^ 2 + (2 * sgn) * ((h x - Q x) * Q x) + t⁻¹ * (Q x) ^ 2 := by
        funext x
        have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        calc
          _ = (Real.sqrt t) ^ 2 * (h x - Q x) ^ 2 +
              2 * sgn * (Real.sqrt t * (Real.sqrt t)⁻¹) * ((h x - Q x) * Q x) +
              sgn ^ 2 * ((Real.sqrt t)⁻¹) ^ 2 * (Q x) ^ 2 := by ring
          _ = _ := by rw [hsqt, hsqti, hsgn, mul_inv_cancel₀ hst_ne]; ring
      have hsum1 : Integrable (fun x : X => t * (h x - Q x) ^ 2 +
          (2 * sgn) * ((h x - Q x) * Q x)) volume :=
        (h2.const_mul t).add (h1.const_mul (2 * sgn))
      rw [hpt, integral_add hsum1 (Q_sq_integrable.const_mul t⁻¹),
        integral_add (h2.const_mul t) (h1.const_mul (2 * sgn)),
        integral_const_mul, integral_const_mul, integral_const_mul]
      rfl
    have hp1 := hquad 1 (by norm_num)
    have hm1 := hquad (-1) (by norm_num)
    rw [hexpand 1 (by norm_num)] at hp1
    rw [hexpand (-1) (by norm_num)] at hm1
    have hupper : t * (∫ x : X, (h x - Q x) ^ 2) + t⁻¹ * c ≤ 2 * (δ * Real.sqrt c) := by
      have hstep : t * (∫ x : X, (h x - Q x) ^ 2) ≤ t * δ ^ 2 :=
        mul_le_mul_of_nonneg_left hh_err.le ht.le
      have hval : t * δ ^ 2 + t⁻¹ * c = 2 * (δ * Real.sqrt c) := by
        dsimp [t]
        have hsqc_sq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
        field_simp [hδ_pos.ne', hsqc.ne']
        nlinarith [hsqc_sq]
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hL_ge : c - δ * Real.sqrt c ≤ L := by
    have hpt : (fun x : X => h x * Q x) = fun x => (Q x) ^ 2 + (h x - Q x) * Q x := by
      funext x; ring
    have hdiff_int : Integrable (fun x : X => (h x - Q x) * Q x) volume :=
      (hh_mem.sub Q_memLp).integrable_mul Q_memLp
    rw [hL_eq, hpt, integral_add Q_sq_integrable hdiff_int]
    change c + ∫ x : X, (h x - Q x) * Q x ≥ _
    linarith [(abs_le.mp hCS_err).1]
  have hL_pos : 0 < L := by
    have h1 : 0 < c - δ * Real.sqrt c := by
      have : δ * Real.sqrt c < Real.sqrt c * Real.sqrt c :=
        mul_lt_mul_of_pos_right hδ_lt hsqc
      rw [Real.mul_self_sqrt hc.le] at this
      linarith
    linarith
  have hAh_le : area h ≤ (Real.sqrt c + δ) ^ 2 := by
    have hpt : (fun x : X => (h x) ^ 2) =
        fun x => (Q x) ^ 2 + 2 * ((h x - Q x) * Q x) + (h x - Q x) ^ 2 := by
      funext x; ring
    have hdiff_mem : MemLp (fun x => h x - Q x) 2 volume := hh_mem.sub Q_memLp
    have h1 : Integrable (fun x : X => (h x - Q x) * Q x) volume :=
      hdiff_mem.integrable_mul Q_memLp
    have h2 : Integrable (fun x : X => (h x - Q x) ^ 2) volume := hdiff_mem.integrable_sq
    have hsum1 : Integrable (fun x : X => (Q x) ^ 2 + 2 * ((h x - Q x) * Q x)) volume :=
      Q_sq_integrable.add (h1.const_mul 2)
    unfold area
    rw [hpt, integral_add hsum1 h2, integral_add Q_sq_integrable (h1.const_mul 2),
      integral_const_mul]
    change c + 2 * (∫ x : X, (h x - Q x) * Q x) + (∫ x : X, (h x - Q x) ^ 2) ≤ _
    have hsqc_sq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
    nlinarith [(abs_le.mp hCS_err).2, hh_err, hsqc_sq]
  have hAh_pos : 0 < area h := by
    by_contra h0
    have ha0 : area h = 0 := le_antisymm (not_lt.mp h0) hAh_nn
    have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      hh_mem.integrable_sq).mp ha0
    have hL0 : L = 0 := by
      rw [hL_eq]
      have hprod0 : (fun x : X => h x * Q x) =ᵐ[volume] fun _ => (0 : ℝ) := by
        filter_upwards [hzero] with x hx
        have : h x = 0 := sq_eq_zero_iff.mp hx
        simp [this]
      rw [integral_congr_ae hprod0, integral_zero]
    linarith
  have hratio : 2 * c - e < 2 * L ^ 2 / area h := by
    have hnum_pos : 0 < c - δ * Real.sqrt c := by
      have : δ * Real.sqrt c < Real.sqrt c * Real.sqrt c :=
        mul_lt_mul_of_pos_right hδ_lt hsqc
      rw [Real.mul_self_sqrt hc.le] at this; linarith
    have hnum_le : (c - δ * Real.sqrt c) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ hnum_pos.le hL_ge 2
    have h1 : 2 * (c - δ * Real.sqrt c) ^ 2 / (Real.sqrt c + δ) ^ 2 ≤ 2 * L ^ 2 / area h := by
      calc
        2 * (c - δ * Real.sqrt c) ^ 2 / (Real.sqrt c + δ) ^ 2
            ≤ 2 * L ^ 2 / (Real.sqrt c + δ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ 2 * L ^ 2 / area h :=
          div_le_div_of_nonneg_left (by positivity) hAh_pos hAh_le
    linarith
  -- Apply Goal 3 to this fixed h and compare F s (trial s) ≤ S s!
  obtain ⟨hev_A, htend⟩ := trial_asymptotics hh_cd hh_cs hh_supp hh_mean hAh_pos hL_pos
  have hC2 : 0 < 2 * C ^ 2 := by have := C_pos; positivity
  have hev_pos : ∀ᶠ s : ℝ in atTop,
      0 < s * (Real.log s) ^ 2 *
        (F s (restore (fun x => B x + (2 * L / (area h * s)) * h x +
          (2 * C / (s * (Real.log s) ^ 2)) * H₀ x)) - J B - 2 * L ^ 2 / (area h * s)) := by
    have h' := htend.eventually (lt_mem_nhds (show -(2 * C ^ 2) < 0 by linarith))
    filter_upwards [h'] with s hs
    linarith
  filter_upwards [hev_A, hev_pos, eventually_gt_atTop (Real.exp 1)] with s hsA hspos hs1
  have hs0 : 0 < s := (Real.exp_pos 1).trans hs1
  have hls : 0 < Real.log s := by
    have := Real.log_lt_log (Real.exp_pos 1) hs1
    rw [Real.log_exp] at this; linarith
  have hF_gt : 2 * L ^ 2 / (area h * s) <
      F s (restore (fun x => B x + (2 * L / (area h * s)) * h x +
        (2 * C / (s * (Real.log s) ^ 2)) * H₀ x)) - J B := by
    have hmul_pos : 0 < s * (Real.log s) ^ 2 := mul_pos hs0 (pow_pos hls 2)
    have hdiff_pos : 0 < F s (restore (fun x => B x + (2 * L / (area h * s)) * h x +
        (2 * C / (s * (Real.log s) ^ 2)) * H₀ x)) - J B - 2 * L ^ 2 / (area h * s) :=
      pos_of_mul_pos_right hspos hmul_pos.le
    linarith
  have hF_le_S : F s (restore (fun x => B x + (2 * L / (area h * s)) * h x +
      (2 * C / (s * (Real.log s) ^ 2)) * H₀ x)) ≤ S s :=
    le_csSup (S_bddAbove hs0) ⟨_, hsA, rfl⟩
  have hs_mul : 2 * L ^ 2 / area h < s * (S s - J B) := by
    have h1 : s * (2 * L ^ 2 / (area h * s)) < s * (S s - J B) :=
      mul_lt_mul_of_pos_left (by linarith) hs0
    have h2 : s * (2 * L ^ 2 / (area h * s)) = 2 * L ^ 2 / area h := by
      field_simp [hs0.ne', hAh_pos.ne']
    linarith
  linarith

end Tf093
