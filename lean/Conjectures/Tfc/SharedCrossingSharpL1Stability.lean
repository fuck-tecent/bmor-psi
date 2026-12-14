import Mathlib

open MeasureTheory

theorem Conjectures.Tfc.SharedCrossingSharpL1Stability : (by
  classical
  exact ∀ {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (h m : X → ℝ) (c K : ℝ), 0 < K → Measurable m →
    MeasureTheory.Integrable h μ → MeasureTheory.Integrable (fun x => m x*h x) μ →
    (∀ᵐ x ∂μ, 0 ≤ (m x-c)*h x) →
    (∀ δ : ℝ, 0 < δ → (∫ x in {x | |m x-c| < δ}, |h x| ∂μ) ≤ K*δ) →
    (∫ x, |h x| ∂μ)^2 ≤ 2*K*|(∫ x, m x*h x ∂μ) - c*(∫ x, h x ∂μ)|) := by
  intro X _ μ h m c K hK hm hh hhm hsign hcond
  set w : X → ℝ := fun x => |h x| with hw_def
  set r : X → ℝ := fun x => |m x - c| with hr_def
  set M : ℝ := ∫ x, w x ∂μ with hM_def
  set G : ℝ := (∫ x, m x * h x ∂μ) - c * (∫ x, h x ∂μ) with hG_def
  have hw_int : Integrable w μ := by
    rw [hw_def]
    exact hh.abs
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x => by
    rw [hw_def]
    exact abs_nonneg (h x)
  have hr_meas : Measurable r := by
    rw [hr_def]
    exact (hm.sub measurable_const).abs
  have hr_nonneg : ∀ x, 0 ≤ r x := fun x => by
    rw [hr_def]
    exact abs_nonneg (m x - c)
  have hM_nonneg : 0 ≤ M := by
    rw [hM_def]
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall hw_nonneg)
  have hInt_mch : Integrable (fun x => (m x - c) * h x) μ := by
    have h1 := hhm.sub (hh.const_mul c)
    exact h1.congr (Filter.Eventually.of_forall (fun x => by
      simp only [Pi.sub_apply]
      ring))
  have hG_eq : (∫ x, (m x - c) * h x ∂μ) = G := by
    rw [hG_def]
    have hpt : (fun x => (m x - c) * h x) = fun x => m x * h x - c * h x := by
      funext x
      ring
    rw [hpt, integral_sub hhm (hh.const_mul c), integral_const_mul]
  have hG_nonneg : 0 ≤ G := by
    have h := integral_nonneg_of_ae hsign
    rwa [hG_eq] at h
  have hrw : (fun x => w x * r x) =ᵐ[μ] (fun x => (m x - c) * h x) := by
    filter_upwards [hsign] with x hx
    rw [hw_def, hr_def]
    have hx' : 0 ≤ h x * (m x - c) := by
      rw [mul_comm]
      exact hx
    rw [← abs_mul, abs_of_nonneg hx']
    ring
  have hInt_rw : Integrable (fun x => w x * r x) μ := hInt_mch.congr hrw.symm
  set ν : Measure X := μ.withDensity (fun x => ENNReal.ofReal (w x)) with hν_def
  have hw_ae : AEMeasurable w μ := hw_int.aestronglyMeasurable.aemeasurable
  have hnn_ae : AEMeasurable (fun x => ENNReal.ofReal (w x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hw_ae
  have hflt : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ⊤ :=
    Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  have hν_real_apply : ∀ s : Set X, MeasurableSet s → ν.real s = ∫ x in s, w x ∂μ := by
    intro s hs
    rw [hν_def, withDensity_real_apply _ hs]
    exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hw_nonneg)
      (hw_int.aestronglyMeasurable.mono_measure Measure.restrict_le_self)).symm
  have hν_real_univ : ν.real Set.univ = M := by
    rw [hν_real_apply Set.univ MeasurableSet.univ, hM_def]
    simp
  have hν_univ_ne_top : ν Set.univ ≠ ⊤ := by
    rw [hν_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (Integrable.lintegral_lt_top hw_int).ne
  have hcond' : ∀ δ : ℝ, 0 < δ → ν.real {x : X | r x < δ} ≤ K * δ := by
    intro δ hδ
    rw [hν_real_apply {x : X | r x < δ} (measurableSet_lt hr_meas measurable_const)]
    have hset : {x : X | r x < δ} = {x : X | |m x - c| < δ} := rfl
    rw [hset]
    simpa only [hw_def] using hcond δ hδ
  have hr_nn_ae : 0 ≤ᵐ[ν] r := Filter.Eventually.of_forall hr_nonneg
  have hInt_r_ν : Integrable r ν := by
    rw [hν_def, integrable_withDensity_iff_integrable_smul₀' hnn_ae hflt]
    exact hInt_rw.congr (Filter.Eventually.of_forall (fun x => by
      simp only [ENNReal.toReal_ofReal (hw_nonneg x), smul_eq_mul]))
  have hInt_r_ν_eq : (∫ x, r x ∂ν) = G := by
    rw [hν_def, integral_withDensity_eq_integral_toReal_smul₀ hnn_ae hflt]
    rw [← hG_eq]
    apply integral_congr_ae
    filter_upwards [hrw] with x hx
    simp only [ENNReal.toReal_ofReal (hw_nonneg x), smul_eq_mul]
    exact hx
  have hlayer : ENNReal.ofReal G = ∫⁻ t in Set.Ioi 0, ν {x : X | t ≤ r x} := by
    calc ENNReal.ofReal G = ENNReal.ofReal (∫ x, r x ∂ν) := by rw [hInt_r_ν_eq]
      _ = ∫⁻ x, ENNReal.ofReal (r x) ∂ν :=
            ofReal_integral_eq_lintegral_ofReal hInt_r_ν hr_nn_ae
      _ = ∫⁻ t in Set.Ioi 0, ν {x : X | t ≤ r x} :=
            lintegral_eq_lintegral_meas_le ν hr_nn_ae hr_meas.aemeasurable
  have hT_nonneg : 0 ≤ M / K := div_nonneg hM_nonneg hK.le
  have hpoint : ∀ t ∈ Set.Ioc (0 : ℝ) (M / K),
      ENNReal.ofReal (M - K * t) ≤ ν {x : X | t ≤ r x} := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hKt : K * t ≤ M := by
      have h2 : t * K ≤ M := (le_div_iff₀ hK).mp ht.2
      linarith
    have hmeasS : MeasurableSet {x : X | r x < t} := measurableSet_lt hr_meas measurable_const
    have hne : {x : X | t ≤ r x} = Set.univ \ {x : X | r x < t} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, true_and, not_lt]
    have hneq : ν {x : X | t ≤ r x} ≠ ⊤ := by
      rw [hne]
      exact measure_ne_top_of_subset Set.sdiff_subset hν_univ_ne_top
    have hreal : ν.real {x : X | t ≤ r x} = M - ν.real {x : X | r x < t} := by
      rw [hne, measureReal_sdiff (by simp) hmeasS hν_univ_ne_top, hν_real_univ]
    rw [← ofReal_measureReal hneq, hreal]
    exact ENNReal.ofReal_le_ofReal (by linarith [hcond' t ht0])
  have hK_cont : Continuous (fun t : ℝ => K * t) := continuous_const.mul continuous_id
  have hK_int : IntervalIntegrable (fun t : ℝ => K * t) volume 0 (M / K) :=
    hK_cont.intervalIntegrable 0 (M / K)
  have hIoc_val : ∫ t in Set.Ioc (0 : ℝ) (M / K), (M - K * t) = M ^ 2 / (2 * K) := by
    rw [← intervalIntegral.integral_of_le hT_nonneg]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hK_int,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num]
    simp only [smul_eq_mul, sub_zero]
    field_simp
    ring
  have hIntOn : IntegrableOn (fun t : ℝ => M - K * t) (Set.Ioc (0 : ℝ) (M / K)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT_nonneg]
    exact (continuous_const.sub hK_cont).intervalIntegrable 0 (M / K)
  have hIoc_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (M / K))]
      (fun t : ℝ => M - K * t) := by
    change ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) (M / K)), 0 ≤ M - K * t
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    have h2 : t * K ≤ M := (le_div_iff₀ hK).mp ht.2
    linarith [ht.1]
  have hstep3 : ENNReal.ofReal (M ^ 2 / (2 * K)) =
      ∫⁻ t in Set.Ioc (0 : ℝ) (M / K), ENNReal.ofReal (M - K * t) := by
    rw [← hIoc_val]
    exact ofReal_integral_eq_lintegral_ofReal hIntOn hIoc_nn
  have hstep1 : (∫⁻ t in Set.Ioc (0 : ℝ) (M / K), ENNReal.ofReal (M - K * t)) ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) (M / K), ν {x : X | t ≤ r x} := by
    apply setLIntegral_mono' measurableSet_Ioc
    intro t ht
    exact hpoint t ht
  have hstep2 : (∫⁻ t in Set.Ioc (0 : ℝ) (M / K), ν {x : X | t ≤ r x}) ≤
      ∫⁻ t in Set.Ioi 0, ν {x : X | t ≤ r x} := lintegral_mono_set Set.Ioc_subset_Ioi_self
  have hmain : ENNReal.ofReal (M ^ 2 / (2 * K)) ≤ ENNReal.ofReal G := by
    calc ENNReal.ofReal (M ^ 2 / (2 * K)) =
        ∫⁻ t in Set.Ioc (0 : ℝ) (M / K), ENNReal.ofReal (M - K * t) := hstep3
      _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) (M / K), ν {x : X | t ≤ r x} := hstep1
      _ ≤ ∫⁻ t in Set.Ioi 0, ν {x : X | t ≤ r x} := hstep2
      _ = ENNReal.ofReal G := hlayer.symm
  have hM2_le : M ^ 2 / (2 * K) ≤ G := (ENNReal.ofReal_le_ofReal_iff hG_nonneg).mp hmain
  have hfinal : M ^ 2 ≤ 2 * K * G := by
    have h2K : (0 : ℝ) < 2 * K := by linarith
    have hval : M ^ 2 = (2 * K) * (M ^ 2 / (2 * K)) := by
      field_simp
    rw [hval]
    exact mul_le_mul_of_nonneg_left hM2_le h2K.le
  rw [abs_of_nonneg hG_nonneg]
  exact hfinal
