import Conjectures.Tfc.Tf095.Elementary

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

noncomputable section

namespace Tf095


/-- The full potential of the unit ball indicator B: equals K on {‖x‖ < R} and the
    convergent exterior Riesz potential (1/σ) ∫_{‖y‖<R} ‖x - y‖^(-3) dy on {‖x‖ ≥ R}. -/
def V_B (x : X) : ℝ :=
  if ‖x‖ < Tf093.R then Tf093.K x
  else (1 / Tf093.σ) * ∫ y : X, if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0

lemma V_B_eq_K {x : X} (hx : ‖x‖ < Tf093.R) : V_B x = Tf093.K x := by
  unfold V_B; exact if_pos hx

lemma V_B_eq_ext {x : X} (hx : Tf093.R ≤ ‖x‖) :
    V_B x = (1 / Tf093.σ) * ∫ y : X, if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0 := by
  unfold V_B; exact if_neg (not_lt.mpr hx)

lemma V_B_nonneg_ext {x : X} (hx : Tf093.R ≤ ‖x‖) : 0 ≤ V_B x := by
  rw [V_B_eq_ext hx]
  refine mul_nonneg (div_nonneg zero_le_one Tf093.σ_pos.le) (integral_nonneg fun y => ?_)
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

lemma ext_kernel_integrable {x : X} (hx : Tf093.R < ‖x‖) :
    Integrable (fun y : X => if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0) volume := by
  have hB_int : Integrable Tf093.B volume := by
    rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
  have hd_pos : 0 < ‖x‖ - Tf093.R := sub_pos.mpr hx
  have hmeas : Measurable (fun y : X => if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0) :=
    Measurable.ite (measurableSet_lt measurable_norm measurable_const)
      ((measurable_const.sub measurable_id).norm.pow_const _) measurable_const
  refine (hB_int.const_mul ((‖x‖ - Tf093.R) ^ (-(3 : ℝ)))).mono' hmeas.aestronglyMeasurable
    (.of_forall fun y => ?_)
  by_cases hy : ‖y‖ < Tf093.R
  · rw [if_pos hy, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hBy : Tf093.B y = 1 := by unfold Tf093.B; exact if_pos hy
    rw [hBy, mul_one]
    have hge : ‖x‖ - Tf093.R ≤ ‖x - y‖ := by
      have htri := norm_sub_norm_le x y
      linarith
    exact Real.rpow_le_rpow_of_nonpos hd_pos hge (by norm_num)
  · rw [if_neg hy, norm_zero]
    have hBy : Tf093.B y = 0 := by unfold Tf093.B; exact if_neg hy
    rw [hBy, mul_zero]

lemma V_B_ext_le_log {x : X} (hx : Tf093.R < ‖x‖) :
    V_B x ≤ Real.log ((‖x‖ + Tf093.R) / (‖x‖ - Tf093.R)) := by
  rw [V_B_eq_ext hx.le]
  have hd_pos : 0 < ‖x‖ - Tf093.R := sub_pos.mpr hx
  have hlt : ‖x‖ - Tf093.R < ‖x‖ + Tf093.R := by linarith [Tf093.R_pos]
  have hann := Tf093.annulus_kernel_integral hd_pos hlt
  have hshift :
      (∫ y : X, if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0) =
        ∫ z : X, if ‖x - z‖ < Tf093.R then ‖z‖ ^ (-(3 : ℝ)) else 0 := by
    let g : X → ℝ := fun z => if ‖x - z‖ < Tf093.R then ‖z‖ ^ (-(3 : ℝ)) else 0
    have h1 : (fun y : X => if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0) =
        fun y => g (x - y) := by
      funext y; simp [g, sub_sub_cancel]
    rw [h1, integral_sub_left_eq_self g volume x]
  have hle_int :
      (∫ z : X, if ‖x - z‖ < Tf093.R then ‖z‖ ^ (-(3 : ℝ)) else 0) ≤
        ∫ z : X, {z : X | ‖x‖ - Tf093.R < ‖z‖ ∧ ‖z‖ < ‖x‖ + Tf093.R}.indicator
          Tf093E.kernel z := by
    have hint1 : Integrable (fun z : X => if ‖x - z‖ < Tf093.R then ‖z‖ ^ (-(3 : ℝ)) else 0)
        volume := by
      have h0 := ext_kernel_integrable hx
      have h1 := h0.comp_sub_left x
      refine h1.congr (.of_forall fun z => ?_)
      simp [sub_sub_cancel]
    refine integral_mono hint1 hann.1 fun z => ?_
    by_cases hz : ‖x - z‖ < Tf093.R
    · rw [if_pos hz]
      have hlow : ‖x‖ - Tf093.R < ‖z‖ := by
        have htri := norm_sub_norm_le x z
        linarith
      have hhigh : ‖z‖ < ‖x‖ + Tf093.R := by
        have htri := norm_sub_norm_le z x
        rw [norm_sub_rev] at htri
        linarith
      rw [indicator_of_mem (show z ∈ {z : X | ‖x‖ - Tf093.R < ‖z‖ ∧ ‖z‖ < ‖x‖ + Tf093.R} from
        ⟨hlow, hhigh⟩)]
      rfl
    · rw [if_neg hz]
      exact indicator_nonneg (fun z _ => Tf093E.kpos z) z
  rw [hshift]
  have hσ := Tf093.σ_pos
  calc
    (1 / Tf093.σ) * (∫ z : X, if ‖x - z‖ < Tf093.R then ‖z‖ ^ (-(3 : ℝ)) else 0)
      ≤ (1 / Tf093.σ) * (Tf093.σ * Real.log ((‖x‖ + Tf093.R) / (‖x‖ - Tf093.R))) := by
        rw [← hann.2]
        exact mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = Real.log ((‖x‖ + Tf093.R) / (‖x‖ - Tf093.R)) := by
        field_simp [hσ.ne']

lemma V_B_ext_le_far {x : X} (hx : 2 * Tf093.R ≤ ‖x‖) :
    V_B x ≤ 8 / (Tf093.σ * ‖x‖ ^ 3) := by
  have hxR : Tf093.R < ‖x‖ := by linarith [Tf093.R_pos]
  rw [V_B_eq_ext hxR.le]
  have hxpos : 0 < ‖x‖ := by linarith [Tf093.R_pos]
  have hB_int : Integrable Tf093.B volume := by
    rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
  have hB_val : (∫ y : X, Tf093.B y) = 1 := by
    have hsq : (fun y : X => (Tf093.B y) ^ 2) = Tf093.B := by
      funext y; unfold Tf093.B; split_ifs <;> norm_num
    rw [← hsq]; exact Tf093.area_B
  have hmono : (∫ y : X, if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0) ≤
      (8 / ‖x‖ ^ 3) * (∫ y : X, Tf093.B y) := by
    rw [← integral_const_mul]
    refine integral_mono (ext_kernel_integrable hxR) (hB_int.const_mul _) fun y => ?_
    by_cases hy : ‖y‖ < Tf093.R
    · rw [if_pos hy]
      have hBy : Tf093.B y = 1 := by unfold Tf093.B; exact if_pos hy
      rw [hBy, mul_one]
      have hge : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have htri := norm_sub_norm_le x y
        linarith
      have hpow : ‖x - y‖ ^ (-(3 : ℝ)) ≤ (‖x‖ / 2) ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)
      refine hpow.trans_eq ?_
      rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, div_pow]
      field_simp [hxpos.ne']
      norm_num
    · rw [if_neg hy]
      have hBy : Tf093.B y = 0 := by unfold Tf093.B; exact if_neg hy
      rw [hBy, mul_zero]
  rw [hB_val, mul_one] at hmono
  have hσ := Tf093.σ_pos
  calc
    (1 / Tf093.σ) * (∫ y : X, if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0)
      ≤ (1 / Tf093.σ) * (8 / ‖x‖ ^ 3) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 8 / (Tf093.σ * ‖x‖ ^ 3) := by field_simp [hσ.ne', hxpos.ne']

/-- Integrability of (‖x‖ - R)^(-1/2) on the shell R < ‖x‖ < 2*R via polar coordinates. -/
lemma radial_ext_rpow_integrable :
    Integrable (fun x : X => if Tf093.R < ‖x‖ ∧ ‖x‖ < 2 * Tf093.R
      then (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 2) else 0) volume := by
  let f : X → ℝ := fun x => if Tf093.R < ‖x‖ ∧ ‖x‖ < 2 * Tf093.R
    then (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 2) else 0
  have hf_meas : Measurable f :=
    Measurable.ite
      ((measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const))
      ((measurable_norm.sub measurable_const).pow_const _) measurable_const
  have hf_nn : ∀ x : X, 0 ≤ f x := by
    intro x; dsimp [f]; split_ifs with h
    · exact Real.rpow_nonneg (by linarith) _
    · exact le_rfl
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall hf_nn)]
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
    have hsmul : ((homeomorphUnitSphereProd X a).2 : ℝ) •
        ((homeomorphUnitSphereProd X a).1 : X) = a.1 := by
      have h1 : (((homeomorphUnitSphereProd X).symm (homeomorphUnitSphereProd X a) : ↑({0}ᶜ : Set X)) : X) =
          ((homeomorphUnitSphereProd X a).2 : ℝ) • ((homeomorphUnitSphereProd X a).1 : X) :=
        homeomorphUnitSphereProd_symm_apply_coe X (homeomorphUnitSphereProd X a)
      have h2 : (homeomorphUnitSphereProd X).symm (homeomorphUnitSphereProd X a) = a :=
        Homeomorph.symm_apply_apply (homeomorphUnitSphereProd X) a
      rw [h2] at h1
      exact h1.symm
    rw [hsmul]
  rw [heq_polar]
  have hrad : ∀ z : (Metric.sphere (0 : X) 1) × Ioi (0 : ℝ),
      g z = ENNReal.ofReal (if Tf093.R < (z.2 : ℝ) ∧ (z.2 : ℝ) < 2 * Tf093.R
        then ((z.2 : ℝ) - Tf093.R) ^ (-(1 : ℝ) / 2) else 0) := by
    intro z
    dsimp [g, f]
    have hnorm : ‖(z.2 : ℝ) • (z.1 : X)‖ = (z.2 : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt z.2.2), mem_sphere_zero_iff_norm.mp z.1.2,
        mul_one]
    rw [hnorm]
  simp_rw [hrad]
  have hprod : (∫⁻ z : (Metric.sphere (0 : X) 1) × Ioi (0 : ℝ),
        ENNReal.ofReal (if Tf093.R < (z.2 : ℝ) ∧ (z.2 : ℝ) < 2 * Tf093.R
          then ((z.2 : ℝ) - Tf093.R) ^ (-(1 : ℝ) / 2) else 0)
        ∂((volume : Measure X).toSphere.prod (Measure.volumeIoiPow 2))) =
      (volume : Measure X).toSphere Set.univ *
        ∫⁻ r : Ioi (0 : ℝ),
          ENNReal.ofReal (if Tf093.R < (r : ℝ) ∧ (r : ℝ) < 2 * Tf093.R
            then ((r : ℝ) - Tf093.R) ^ (-(1 : ℝ) / 2) else 0)
          ∂(Measure.volumeIoiPow 2) := by
    rw [lintegral_prod]
    · simp only [lintegral_const, mul_comm]
    · exact ((Measurable.ite
        ((measurableSet_lt measurable_const measurable_subtype_coe).inter
          (measurableSet_lt measurable_subtype_coe measurable_const))
        ((measurable_subtype_coe.sub measurable_const).pow_const _)
        measurable_const).ennreal_ofReal).comp measurable_snd |>.aemeasurable
  rw [hprod]
  refine ENNReal.mul_lt_top (measure_lt_top _ _) ?_
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
  swap
  · fun_prop
  swap
  · exact ((Measurable.ite
      ((measurableSet_lt measurable_const measurable_subtype_coe).inter
        (measurableSet_lt measurable_subtype_coe measurable_const))
      ((measurable_subtype_coe.sub measurable_const).pow_const _)
      measurable_const).ennreal_ofReal)
  have hle : ∀ r : Ioi (0 : ℝ),
      ENNReal.ofReal ((r : ℝ) ^ 2) *
        ENNReal.ofReal (if Tf093.R < (r : ℝ) ∧ (r : ℝ) < 2 * Tf093.R
          then ((r : ℝ) - Tf093.R) ^ (-(1 : ℝ) / 2) else 0) ≤
      ENNReal.ofReal ((2 * Tf093.R) ^ 2) *
        (Set.Ioo Tf093.R (2 * Tf093.R)).indicator
          (fun t : ℝ => ENNReal.ofReal ((t - Tf093.R) ^ (-(1 : ℝ) / 2))) (r : ℝ) := by
    intro r
    by_cases hr : Tf093.R < (r : ℝ) ∧ (r : ℝ) < 2 * Tf093.R
    · rw [if_pos hr, indicator_of_mem hr]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ r.2.le hr.2.le 2)) _
    · rw [if_neg hr, ENNReal.ofReal_zero, mul_zero]
      exact zero_le
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_const_mul]
  swap
  · exact ((measurable_subtype_coe.sub measurable_const).pow_const _).ennreal_ofReal.indicator
      (measurableSet_Ioo.preimage measurable_subtype_coe)
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [lintegral_subtype_comap measurableSet_Ioi]
  have hsub : Set.Ioo Tf093.R (2 * Tf093.R) ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht; exact Tf093.R_pos.trans ht.1
  have hind : (∫⁻ t : ℝ in Set.Ioi 0,
      (Set.Ioo Tf093.R (2 * Tf093.R)).indicator
        (fun t : ℝ => ENNReal.ofReal ((t - Tf093.R) ^ (-(1 : ℝ) / 2))) t) =
      ∫⁻ t : ℝ in Set.Ioo Tf093.R (2 * Tf093.R),
        ENNReal.ofReal ((t - Tf093.R) ^ (-(1 : ℝ) / 2)) := by
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr hsub]
  rw [hind]
  -- Shift t ↦ t - R to Ioo 0 R
  have hshift : (∫⁻ t : ℝ in Set.Ioo Tf093.R (2 * Tf093.R),
      ENNReal.ofReal ((t - Tf093.R) ^ (-(1 : ℝ) / 2))) =
      ∫⁻ u : ℝ in Set.Ioo 0 Tf093.R, ENNReal.ofReal (u ^ (-(1 : ℝ) / 2)) := by
    have hpre : (fun t : ℝ => t - Tf093.R) ⁻¹' Set.Ioo 0 Tf093.R =
        Set.Ioo Tf093.R (2 * Tf093.R) := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp_sub : MeasurePreserving (fun t : ℝ => t - Tf093.R) volume volume :=
      measurePreserving_sub_right volume Tf093.R
    have hmeas_pre : MeasurableSet ((fun t : ℝ => t - Tf093.R) ⁻¹' Set.Ioo 0 Tf093.R) :=
      measurableSet_Ioo.preimage (measurable_id.sub measurable_const)
    rw [← hpre, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hmeas_pre]
    have heq : (fun t : ℝ => ((fun t : ℝ => t - Tf093.R) ⁻¹' Set.Ioo 0 Tf093.R).indicator
        (fun t : ℝ => ENNReal.ofReal ((t - Tf093.R) ^ (-(1 : ℝ) / 2))) t) =
        fun t => (Set.Ioo 0 Tf093.R).indicator
          (fun u : ℝ => ENNReal.ofReal (u ^ (-(1 : ℝ) / 2))) (t - Tf093.R) := by
      funext t; simp only [Set.indicator, Set.mem_preimage, Set.mem_Ioo]
    rw [heq]
    exact hmp_sub.lintegral_comp_emb (MeasurableEquiv.subRight Tf093.R).measurableEmbedding
      (fun u : ℝ => (Set.Ioo 0 Tf093.R).indicator (fun u => ENNReal.ofReal (u ^ (-(1 : ℝ) / 2))) u)
  rw [hshift]
  have hint_u : IntegrableOn (fun u : ℝ => u ^ (-(1 : ℝ) / 2)) (Set.Ioo 0 Tf093.R) volume :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num) |>.1.mono_set Ioo_subset_Ioc_self
  have hfin := hint_u.2
  rw [hasFiniteIntegral_iff_ofReal] at hfin
  · exact hfin
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact Real.rpow_nonneg hu.1.le _

lemma V_B_aestronglyMeasurable : AEStronglyMeasurable V_B volume := by
  have hK_meas : Measurable Tf093.K := by
    unfold Tf093.K
    exact measurable_const.add ((measurable_const.sub (measurable_norm.pow_const 2)).log.div_const 2)
  have hext_meas : Measurable (fun x : X =>
      (1 / Tf093.σ) * ∫ y : X, if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0) := by
    refine measurable_const.mul ?_
    have hprod : Measurable (fun p : X × X =>
        if ‖p.2‖ < Tf093.R then ‖p.1 - p.2‖ ^ (-(3 : ℝ)) else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd.norm measurable_const)
        ((measurable_fst.sub measurable_snd).norm.pow_const _) measurable_const
    exact hprod.stronglyMeasurable.integral_prod_right.measurable
  exact (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    hK_meas hext_meas).aestronglyMeasurable

/-- The exterior potential (1 - B) * V_B is in L²(ℝ³). -/
lemma V_B_ext_sq_integrable : Integrable (fun x : X => (1 - Tf093.B x) * (V_B x) ^ 2) volume := by
  have hB_meas : Measurable Tf093.B := by
    rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
  have hm : AEStronglyMeasurable (fun x : X => (1 - Tf093.B x) * (V_B x) ^ 2) volume :=
    (measurable_const.sub hB_meas).aestronglyMeasurable.mul (V_B_aestronglyMeasurable.pow 2)
  -- Dominate on {R < ‖x‖ < 2R} by C₁ * (1 + (‖x‖ - R)^(-1/2)) and on {‖x‖ ≥ 2R} by C₂ * rw_inv x
  let C_far : ℝ := (64 / Tf093.σ ^ 2) * ((2 / (2 * Tf093.R) + 1) ^ 4 / (2 * Tf093.R) ^ 2)
  let dom : X → ℝ := fun x =>
    (if Tf093.R < ‖x‖ ∧ ‖x‖ < 2 * Tf093.R then
      32 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 2) + 2 * (Real.log (3 * Tf093.R + 1)) ^ 2
    else 0) + C_far * Tf093E.rw_inv x
  have hshell_const : Integrable (fun x : X =>
      if Tf093.R < ‖x‖ ∧ ‖x‖ < 2 * Tf093.R then 2 * (Real.log (3 * Tf093.R + 1)) ^ 2 else 0)
      volume := by
    have hsub : {x : X | Tf093.R < ‖x‖ ∧ ‖x‖ < 2 * Tf093.R} ⊆ closedBall (0 : X) (2 * Tf093.R) := by
      intro x hx; simp [mem_closedBall_zero_iff, hx.2.le]
    have hfin : volume {x : X | Tf093.R < ‖x‖ ∧ ‖x‖ < 2 * Tf093.R} < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
    have hind : (fun x : X =>
        if Tf093.R < ‖x‖ ∧ ‖x‖ < 2 * Tf093.R then 2 * (Real.log (3 * Tf093.R + 1)) ^ 2 else 0) =
        {x : X | Tf093.R < ‖x‖ ∧ ‖x‖ < 2 * Tf093.R}.indicator
          (fun _ => 2 * (Real.log (3 * Tf093.R + 1)) ^ 2) := by
      funext x; simp [Set.indicator]
    rw [hind]
    exact (integrable_indicator_iff ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const))).mpr (integrableOn_const hfin.ne)
  have hdom_int : Integrable dom volume := by
    have h1 : Integrable (fun x : X =>
        if Tf093.R < ‖x‖ ∧ ‖x‖ < 2 * Tf093.R then
          32 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 2) + 2 * (Real.log (3 * Tf093.R + 1)) ^ 2
        else 0) volume := by
      have heq : (fun x : X =>
          if Tf093.R < ‖x‖ ∧ ‖x‖ < 2 * Tf093.R then
            32 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 2) + 2 * (Real.log (3 * Tf093.R + 1)) ^ 2
          else 0) =
          fun x => 32 * (if Tf093.R < ‖x‖ ∧ ‖x‖ < 2 * Tf093.R
            then (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 2) else 0) +
            (if Tf093.R < ‖x‖ ∧ ‖x‖ < 2 * Tf093.R
              then 2 * (Real.log (3 * Tf093.R + 1)) ^ 2 else 0) := by
        funext x; split_ifs <;> ring
      rw [heq]
      exact (radial_ext_rpow_integrable.const_mul 32).add hshell_const
    exact h1.add (Tf093E.rw_inv_int.const_mul C_far)
  have hsphere : ∀ᵐ x : X ∂volume, ‖x‖ ≠ Tf093.R := by
    rw [ae_iff]
    have he : {x : X | ¬ ‖x‖ ≠ Tf093.R} = Metric.sphere (0 : X) Tf093.R := by ext x; simp
    rw [he, Measure.addHaar_sphere]
  refine hdom_int.mono' hm ?_
  filter_upwards [hsphere] with x hx_ne
  have hR := Tf093.R_pos
  have hCfar_nn : 0 ≤ C_far := by dsimp [C_far]; positivity
  have hrwinv_nn : 0 ≤ Tf093E.rw_inv x := by unfold Tf093E.rw_inv; positivity
  by_cases hlt : ‖x‖ < Tf093.R
  · have hBx : Tf093.B x = 1 := by unfold Tf093.B; exact if_pos hlt
    rw [hBx, sub_self, zero_mul, norm_zero]
    dsimp [dom]
    rw [if_neg (fun h => not_lt.mpr hlt.le h.1), zero_add]
    exact mul_nonneg hCfar_nn hrwinv_nn
  · have hgt : Tf093.R < ‖x‖ := lt_of_le_of_ne (not_lt.mp hlt) hx_ne.symm
    have hBx : Tf093.B x = 0 := by unfold Tf093.B; exact if_neg hlt
    rw [hBx, sub_zero, one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases h2R : ‖x‖ < 2 * Tf093.R
    · have hvb_nn := V_B_nonneg_ext hgt.le
      have hvb_le := V_B_ext_le_log hgt
      have ht_pos : 0 < ‖x‖ - Tf093.R := sub_pos.mpr hgt
      have hratio_le : (‖x‖ + Tf093.R) / (‖x‖ - Tf093.R) ≤ (3 * Tf093.R + 1) / (‖x‖ - Tf093.R) :=
        div_le_div_of_nonneg_right (by linarith) ht_pos.le
      have hlog_le : Real.log ((‖x‖ + Tf093.R) / (‖x‖ - Tf093.R)) ≤
          Real.log (3 * Tf093.R + 1) - Real.log (‖x‖ - Tf093.R) := by
        calc
          Real.log ((‖x‖ + Tf093.R) / (‖x‖ - Tf093.R))
            ≤ Real.log ((3 * Tf093.R + 1) / (‖x‖ - Tf093.R)) :=
              Real.log_le_log (by positivity) hratio_le
          _ = Real.log (3 * Tf093.R + 1) - Real.log (‖x‖ - Tf093.R) :=
              Real.log_div (by positivity) ht_pos.ne'
      have habs_log : |Real.log (‖x‖ - Tf093.R)| ≤
          4 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4) + Real.log (3 * Tf093.R + 1) := by
        exact Tf093.abs_log_le_const_add_rpow ht_pos (by linarith) (by linarith)
      have hvb_bound : V_B x ≤ 4 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4) +
          2 * Real.log (3 * Tf093.R + 1) := by
        have hneg : -Real.log (‖x‖ - Tf093.R) ≤ |Real.log (‖x‖ - Tf093.R)| := neg_le_abs _
        linarith
      have hsq : (V_B x) ^ 2 ≤
          2 * (4 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4)) ^ 2 +
            2 * (2 * Real.log (3 * Tf093.R + 1)) ^ 2 := by
        have h1 : (V_B x) ^ 2 ≤
            (4 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4) + 2 * Real.log (3 * Tf093.R + 1)) ^ 2 :=
          pow_le_pow_left₀ hvb_nn hvb_bound 2
        nlinarith [sq_nonneg (4 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4) -
          2 * Real.log (3 * Tf093.R + 1))]
      have hrpow_sq : ((‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4)) ^ 2 =
          (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
        norm_num
      -- Wait: 2 * (2 * log)^2 = 8 * log^2, so let's be careful: we actually had
      -- V_B x ≤ log(3R+1) + (-log(‖x‖-R)); for t = ‖x‖-R < R, if t ≥ 1 then -log t ≤ 0!
      -- Even cleaner: -log(t) ≤ 4 * t^(-1/4) ALWAYS for t > 0!
      have hneg_log : -Real.log (‖x‖ - Tf093.R) ≤ 4 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4) := by
        have hu_pos : 0 < (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos ht_pos _
        have h := Real.log_le_sub_one_of_pos hu_pos
        rw [Real.log_rpow ht_pos] at h
        linarith
      have hvb_tight : V_B x ≤ 4 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4) +
          Real.log (3 * Tf093.R + 1) := by linarith
      have hsq2 : (V_B x) ^ 2 ≤
          32 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 2) + 2 * (Real.log (3 * Tf093.R + 1)) ^ 2 := by
        have h1 : (V_B x) ^ 2 ≤
            (4 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4) + Real.log (3 * Tf093.R + 1)) ^ 2 :=
          pow_le_pow_left₀ hvb_nn hvb_tight 2
        have h2 : (4 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4) + Real.log (3 * Tf093.R + 1)) ^ 2 ≤
            2 * (4 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4)) ^ 2 +
              2 * (Real.log (3 * Tf093.R + 1)) ^ 2 := by
          nlinarith [sq_nonneg (4 * (‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4) -
            Real.log (3 * Tf093.R + 1))]
        calc
          (V_B x) ^ 2 ≤ _ := h1.trans h2
          _ = 32 * ((‖x‖ - Tf093.R) ^ (-(1 : ℝ) / 4)) ^ 2 +
                2 * (Real.log (3 * Tf093.R + 1)) ^ 2 := by ring
          _ = _ := by rw [hrpow_sq]
      dsimp [dom]
      rw [if_pos ⟨hgt, h2R⟩]
      linarith [mul_nonneg hCfar_nn hrwinv_nn]
    · have hge2R : 2 * Tf093.R ≤ ‖x‖ := not_lt.mp h2R
      have hvb_nn := V_B_nonneg_ext hgt.le
      have hvb_far := V_B_ext_le_far hge2R
      have hsq : (V_B x) ^ 2 ≤ 64 / (Tf093.σ ^ 2 * ‖x‖ ^ 6) := by
        have h1 := pow_le_pow_left₀ hvb_nn hvb_far 2
        refine h1.trans_eq ?_
        rw [div_pow, mul_pow, ← pow_mul]
        norm_num
      have hxpos : 0 < ‖x‖ := by linarith
      have hrwgt_le : Tf093E.rwgt x ≤ (2 / (2 * Tf093.R) + 1) * ‖x‖ := by
        unfold Tf093E.rwgt
        have h2 : 2 ≤ (2 / (2 * Tf093.R)) * ‖x‖ := by
          have : 2 = (2 / (2 * Tf093.R)) * (2 * Tf093.R) := by field_simp [hR.ne']
          calc (2 : ℝ) = (2 / (2 * Tf093.R)) * (2 * Tf093.R) := this
            _ ≤ (2 / (2 * Tf093.R)) * ‖x‖ := by
              exact mul_le_mul_of_nonneg_left hge2R (by positivity)
        linarith
      have hrwgt_pow : (Tf093E.rwgt x) ^ 4 ≤ (2 / (2 * Tf093.R) + 1) ^ 4 * ‖x‖ ^ 4 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by unfold Tf093E.rwgt; linarith) hrwgt_le 4
      have hx2 : (2 * Tf093.R) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hge2R 2
      have hfar_bound : 64 / (Tf093.σ ^ 2 * ‖x‖ ^ 6) ≤ C_far * Tf093E.rw_inv x := by
        dsimp [C_far]; unfold Tf093E.rw_inv
        have hσ := Tf093.σ_pos
        have hrw_pos : 0 < Tf093E.rwgt x := by unfold Tf093E.rwgt; linarith
        rw [div_eq_mul_inv, show (Tf093.σ ^ 2 * ‖x‖ ^ 6)⁻¹ = (Tf093.σ ^ 2)⁻¹ * (‖x‖ ^ 6)⁻¹ by
          rw [mul_inv]]
        have hinv : (‖x‖ ^ 6)⁻¹ ≤ ((2 / (2 * Tf093.R) + 1) ^ 4 / (2 * Tf093.R) ^ 2) *
            ((Tf093E.rwgt x) ^ 4)⁻¹ := by
          have hmul : (2 * Tf093.R) ^ 2 * (Tf093E.rwgt x) ^ 4 ≤
              (2 / (2 * Tf093.R) + 1) ^ 4 * ‖x‖ ^ 6 := by
            calc
              (2 * Tf093.R) ^ 2 * (Tf093E.rwgt x) ^ 4
                ≤ ‖x‖ ^ 2 * ((2 / (2 * Tf093.R) + 1) ^ 4 * ‖x‖ ^ 4) :=
                  mul_le_mul hx2 hrwgt_pow (by positivity) (by positivity)
              _ = (2 / (2 * Tf093.R) + 1) ^ 4 * ‖x‖ ^ 6 := by ring
          exact le_of_mul_le_mul_right (a := (2 * Tf093.R) ^ 2 * (Tf093E.rwgt x) ^ 4)
            (by
              calc
                (‖x‖ ^ 6)⁻¹ * ((2 * Tf093.R) ^ 2 * (Tf093E.rwgt x) ^ 4)
                  ≤ (‖x‖ ^ 6)⁻¹ * ((2 / (2 * Tf093.R) + 1) ^ 4 * ‖x‖ ^ 6) :=
                    mul_le_mul_of_nonneg_left hmul (by positivity)
                _ = (2 / (2 * Tf093.R) + 1) ^ 4 := by field_simp [hxpos.ne']
                _ = ((2 / (2 * Tf093.R) + 1) ^ 4 / (2 * Tf093.R) ^ 2) *
                      ((Tf093E.rwgt x) ^ 4)⁻¹ * ((2 * Tf093.R) ^ 2 * (Tf093E.rwgt x) ^ 4) := by
                    field_simp [hR.ne', hrw_pos.ne'])
            (by positivity)
        have hstep := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 64 / Tf093.σ ^ 2 by positivity)
        calc
          64 * ((Tf093.σ ^ 2)⁻¹ * (‖x‖ ^ 6)⁻¹)
            = (64 / Tf093.σ ^ 2) * (‖x‖ ^ 6)⁻¹ := by ring
          _ ≤ (64 / Tf093.σ ^ 2) *
                (((2 / (2 * Tf093.R) + 1) ^ 4 / (2 * Tf093.R) ^ 2) * ((Tf093E.rwgt x) ^ 4)⁻¹) :=
              hstep
          _ = 64 / Tf093.σ ^ 2 * ((2 / (2 * Tf093.R) + 1) ^ 4 / (2 * Tf093.R) ^ 2) *
                ((Tf093E.rwgt x) ^ 4)⁻¹ := by ring
      dsimp [dom]
      rw [if_neg (fun h => h2R h.2), zero_add]
      exact hsq.trans hfar_bound

/-- Full L² membership of V_B on ℝ³. -/
lemma V_B_memLp : MemLp V_B 2 volume := by
  rw [memLp_two_iff_integrable_sq V_B_aestronglyMeasurable]
  have hint_in : Integrable (fun x : X => Tf093.B x * (Tf093.K x) ^ 2) volume :=
    Tf093.B_mul_K_sq_integrable
  have hint_out := V_B_ext_sq_integrable
  have heq : (fun x : X => (V_B x) ^ 2) =
      fun x => Tf093.B x * (Tf093.K x) ^ 2 + (1 - Tf093.B x) * (V_B x) ^ 2 := by
    funext x
    by_cases hx : ‖x‖ < Tf093.R
    · have hBx : Tf093.B x = 1 := by unfold Tf093.B; exact if_pos hx
      rw [hBx, V_B_eq_K hx]; ring
    · have hBx : Tf093.B x = 0 := by unfold Tf093.B; exact if_neg hx
      rw [hBx]; ring
  rw [heq]
  exact hint_in.add hint_out

/-! ## Espace & Near-Energy Closure for A f and f - B -/

lemma espace_of_A {f : X → ℝ} (hf : Tf093.A f) : Tf093E.Espace f := by
  have hsq : Integrable (fun x : X => (f x) ^ 2) volume := by
    refine hf.2.2.2.1.mono' (hf.1.pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
    have hW1 : 1 ≤ Tf093.W x := by
      unfold Tf093.W
      have : 0 ≤ Real.log (2 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f x)]
  refine ⟨(memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).mpr hsq, ?_⟩
  have hW : (fun x : X => f x ^ 2 * (1 + Real.log (2 + ‖x‖))) =
      fun x => Tf093.W x * f x ^ 2 := by
    funext x; unfold Tf093.W; ring
  rw [hW]
  exact hf.2.2.2.1

lemma espace_B : Tf093E.Espace Tf093.B := by
  have hmem : MemLp Tf093.B 2 volume := by
    rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_memLp 3 2
  refine ⟨hmem, ?_⟩
  have hW_int : Integrable (fun x : X => (1 + Real.log (2 + Tf093.R)) * (Tf093.B x) ^ 2) volume :=
    hmem.integrable_sq.const_mul _
  refine hW_int.mono'
    (hmem.integrable_sq.aestronglyMeasurable.mul
      (measurable_const.add (measurable_const.add measurable_norm).log).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  by_cases hx : ‖x‖ < Tf093.R
  · have hBx : Tf093.B x = 1 := by unfold Tf093.B; exact if_pos hx
    rw [hBx, one_pow, one_mul, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by
        have : 0 ≤ Real.log (2 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
        linarith)]
    have hlog : Real.log (2 + ‖x‖) ≤ Real.log (2 + Tf093.R) :=
      Real.log_le_log (by linarith [norm_nonneg x]) (by linarith)
    linarith
  · have hBx : Tf093.B x = 0 := by unfold Tf093.B; exact if_neg hx
    rw [hBx]; simp

lemma espace_sub {f g : X → ℝ} (hf : Tf093E.Espace f) (hg : Tf093E.Espace g) :
    Tf093E.Espace (fun x => f x - g x) := by
  have hmem : MemLp (fun x => f x - g x) 2 volume := hf.1.sub hg.1
  refine ⟨hmem, ?_⟩
  have hdom : Integrable (fun x : X =>
      2 * (f x ^ 2 * (1 + Real.log (2 + ‖x‖))) +
        2 * (g x ^ 2 * (1 + Real.log (2 + ‖x‖)))) volume :=
    (hf.2.const_mul 2).add (hg.2.const_mul 2)
  refine hdom.mono'
    (hmem.integrable_sq.aestronglyMeasurable.mul
      (measurable_const.add (measurable_const.add measurable_norm).log).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  have hW_nn : 0 ≤ 1 + Real.log (2 + ‖x‖) := by
    have : 0 ≤ Real.log (2 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hW_nn)]
  have hsq : (f x - g x) ^ 2 ≤ 2 * f x ^ 2 + 2 * g x ^ 2 := by
    nlinarith [sq_nonneg (f x + g x)]
  nlinarith

lemma nr_integrable_of_A {f : X → ℝ} (hf : Tf093.A f) :
    Integrable (Tf093E.nr 1 f) volume :=
  Tf093E.H_int hf.1.aestronglyMeasurable hf.2.2.1

lemma nr_integrable_sub {f g : X → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hnf : Integrable (Tf093E.nr 1 f) volume) (hng : Integrable (Tf093E.nr 1 g) volume) :
    Integrable (Tf093E.nr 1 (fun x => f x - g x)) volume := by
  have hmem : MemLp (fun x => f x - g x) 2 volume := hf.sub hg
  have hdom : Integrable (fun z : X => 2 * Tf093E.nr 1 f z + 2 * Tf093E.nr 1 g z) volume :=
    (hnf.const_mul 2).add (hng.const_mul 2)
  refine hdom.mono' (Tf093E.nr_meas hmem.aestronglyMeasurable 1) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Tf093E.nr_nn _ 1 z)]
  unfold Tf093E.nr
  split_ifs
  · have hf' : MemLp (fun x => f (x + z) - f x) 2 volume :=
      (hf.comp_measurePreserving (measurePreserving_add_right volume z)).sub hf
    have hg' : MemLp (fun x => g (x + z) - g x) 2 volume :=
      (hg.comp_measurePreserving (measurePreserving_add_right volume z)).sub hg
    have h1 := hf'.integrable_sq
    have h2 := hg'.integrable_sq
    have hsub : Integrable (fun x => ((f (x + z) - g (x + z)) - (f x - g x)) ^ 2) volume :=
      (hf'.sub hg').integrable_sq.congr (.of_forall fun x => by dsimp only [Pi.sub_apply]; ring)
    have hinc : Tf093E.inc (fun x => f x - g x) z ≤ 2 * Tf093E.inc f z + 2 * Tf093E.inc g z := by
      unfold Tf093E.inc
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
      refine integral_mono hsub ((h1.const_mul 2).add (h2.const_mul 2)) fun x => ?_
      nlinarith [sq_nonneg ((f (x + z) - f x) + (g (x + z) - g x))]
    have hk := Tf093E.kpos z
    nlinarith
  · linarith

lemma nrCross_integrable_general {f g : X → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hnf : Integrable (Tf093E.nr 1 f) volume) (hng : Integrable (Tf093E.nr 1 g) volume) :
    Integrable (Tf093.nrCross f g) volume := by
  have hsub := nr_integrable_sub hf hg hnf hng
  have heq : Tf093.nrCross f g = fun z =>
      (Tf093E.nr 1 f z + Tf093E.nr 1 g z - Tf093E.nr 1 (fun x => f x - g x) z) / 2 := by
    funext z
    unfold Tf093.nrCross Tf093E.nr
    split_ifs
    · have hf' : MemLp (fun x => f (x + z) - f x) 2 volume :=
        (hf.comp_measurePreserving (measurePreserving_add_right volume z)).sub hf
      have hg' : MemLp (fun x => g (x + z) - g x) 2 volume :=
        (hg.comp_measurePreserving (measurePreserving_add_right volume z)).sub hg
      have h1 := hf'.integrable_sq
      have h2 := hg'.integrable_sq
      have h12 := hf'.integrable_mul hg'
      have hinc : Tf093E.inc (fun x => f x - g x) z =
          Tf093E.inc f z + Tf093E.inc g z - 2 * Tf093.incCross f g z := by
        unfold Tf093E.inc Tf093.incCross
        calc
          _ = ∫ x, ((f (x + z) - f x) ^ 2 + (g (x + z) - g x) ^ 2 -
                2 * ((f (x + z) - f x) * (g (x + z) - g x))) := by
            congr 1; funext x; ring
          _ = _ := by
            have h1p2 : Integrable (fun x : X => (f (x + z) - f x) ^ 2 + (g (x + z) - g x) ^ 2) volume :=
              h1.add h2
            have h12' : Integrable (fun x : X => 2 * ((f (x + z) - f x) * (g (x + z) - g x))) volume :=
              h12.const_mul 2
            rw [integral_sub h1p2 h12', integral_add h1 h2, integral_const_mul]
      rw [hinc]; ring
    · ring
  rw [heq]
  exact ((hnf.add hng).sub hsub).div_const 2

lemma frCross_integrable_general {f g : X → ℝ} (hf : Tf093E.Espace f) (hg : Tf093E.Espace g) :
    Integrable (Tf093.frCross f g) volume := by
  have hi := Tf093E.mp.integrable_comp_of_integrable (Tf093E.far_int hf hg)
  have hfib : (fun z : X => ∫ x : X, Tf093E.far f g (Tf093E.shear (x, z))) =ᵐ[volume]
      Tf093.frCross f g := by
    have hs : ∀ᵐ z : X ∂volume, ‖z‖ ≠ 1 := by
      rw [ae_iff]
      have he : {z : X | ¬ ‖z‖ ≠ 1} = Metric.sphere (0 : X) 1 := by ext z; simp
      rw [he, Measure.addHaar_sphere]
    filter_upwards [hs] with z hz
    change (∫ x : X, Tf093E.far f g (x, x + z)) = Tf093.frCross f g z
    have hn (x : X) : ‖x - (x + z)‖ = ‖z‖ := by
      rw [show x - (x + z) = -z by abel, norm_neg]
    have he : 1 ≤ ‖z‖ ↔ 1 < ‖z‖ := ⟨fun h => lt_of_le_of_ne h hz.symm, fun h => h.le⟩
    simp only [Tf093E.far, hn, he, Tf093.frCross, Tf093.corrCross, Tf093E.kernel_eq]
    by_cases h : 1 < ‖z‖
    · simp only [h, ite_true, div_eq_mul_inv, integral_mul_const]; ring
    · simp only [h, ite_false, integral_zero]
  exact hi.integral_prod_right.congr hfib

/-- Exact quadratic expansion J f = J B + 2 * bilin B (f - B) + J (f - B) for any f ∈ A. -/
lemma J_expand_bilin {f : X → ℝ} (hf : Tf093.A f) :
    Tf093.J f = Tf093.J Tf093.B + 2 * Tf093.bilin Tf093.B (fun x => f x - Tf093.B x) +
      Tf093.J (fun x => f x - Tf093.B x) := by
  let h : X → ℝ := fun x => f x - Tf093.B x
  have hEf := espace_of_A hf
  have hEB := espace_B
  have hEh := espace_sub hEf hEB
  have hnf := nr_integrable_of_A hf
  have hnB := Tf093.nice_B.near
  have hnh := nr_integrable_sub hEf.1 hEB.1 hnf hnB
  have hnc := nrCross_integrable_general hEB.1 hEh.1 hnB hnh
  have hfc := frCross_integrable_general hEB hEh
  have hfrB := Tf093.nice_B.fr_int
  have hfrh : Integrable (Tf093E.fr 1 h) volume := by
    have hi := Tf093E.mp.integrable_comp_of_integrable (Tf093E.far_int hEh hEh)
    exact hi.integral_prod_right.congr (Tf093E.far_fiber h)
  have hJf : Tf093.J f = Tf093.κ * Tf093.area f - (∫ z, Tf093E.nr 1 f z) / (2 * Tf093.σ) +
      (∫ z, Tf093E.fr 1 f z) / Tf093.σ := by
    unfold Tf093.J
    have hH : (Tf093.H f).toReal = ∫ z, Tf093E.nr 1 f z := (Tf093E.H_val hnf).2
    rw [hH]
    rfl
  have hJB : Tf093.J Tf093.B = Tf093.κ * Tf093.area Tf093.B -
      (∫ z, Tf093E.nr 1 Tf093.B z) / (2 * Tf093.σ) +
      (∫ z, Tf093E.fr 1 Tf093.B z) / Tf093.σ := Tf093.nice_B.J_expanded
  have hJh : Tf093.J h = Tf093.κ * Tf093.area h - (∫ z, Tf093E.nr 1 h z) / (2 * Tf093.σ) +
      (∫ z, Tf093E.fr 1 h z) / Tf093.σ := by
    unfold Tf093.J
    have hH : (Tf093.H h).toReal = ∫ z, Tf093E.nr 1 h z := (Tf093E.H_val hnh).2
    rw [hH]
    rfl
  have harea : Tf093.area f = Tf093.area Tf093.B + 2 * (∫ x : X, Tf093.B x * h x) + Tf093.area h := by
    unfold Tf093.area
    have h1 := hEB.1.integrable_sq
    have h2 := hEh.1.integrable_sq
    have h12 := hEB.1.integrable_mul hEh.1
    have hpt : (fun x : X => (f x) ^ 2) =
        fun x => (Tf093.B x) ^ 2 + 2 * (Tf093.B x * h x) + (h x) ^ 2 := by
      funext x; dsimp [h]; ring
    have h12' : Integrable (fun x : X => 2 * (Tf093.B x * h x)) volume := h12.const_mul 2
    have h1_12 : Integrable (fun x : X => (Tf093.B x) ^ 2 + 2 * (Tf093.B x * h x)) volume :=
      h1.add h12'
    rw [hpt, integral_add h1_12 h2, integral_add h1 h12', integral_const_mul]
  have hnr : (∫ z : X, Tf093E.nr 1 f z) =
      (∫ z : X, Tf093E.nr 1 Tf093.B z) + 2 * (∫ z : X, Tf093.nrCross Tf093.B h z) +
        (∫ z : X, Tf093E.nr 1 h z) := by
    have hpt : Tf093E.nr 1 f =
        fun z => Tf093E.nr 1 Tf093.B z + 2 * Tf093.nrCross Tf093.B h z + Tf093E.nr 1 h z := by
      funext z; unfold Tf093E.nr Tf093.nrCross
      split_ifs
      · have hB' : MemLp (fun x => Tf093.B (x + z) - Tf093.B x) 2 volume :=
          (hEB.1.comp_measurePreserving (measurePreserving_add_right volume z)).sub hEB.1
        have hh' : MemLp (fun x => h (x + z) - h x) 2 volume :=
          (hEh.1.comp_measurePreserving (measurePreserving_add_right volume z)).sub hEh.1
        have hinc : Tf093E.inc f z = Tf093E.inc Tf093.B z + 2 * Tf093.incCross Tf093.B h z +
            Tf093E.inc h z := by
          unfold Tf093E.inc Tf093.incCross
          have h1 := hB'.integrable_sq
          have h2 := hh'.integrable_sq
          have h12 := hB'.integrable_mul hh'
          calc
            _ = ∫ x, ((Tf093.B (x + z) - Tf093.B x) ^ 2 +
                  2 * ((Tf093.B (x + z) - Tf093.B x) * (h (x + z) - h x)) +
                  (h (x + z) - h x) ^ 2) := by
              congr 1; funext x; dsimp [h]; ring
            _ = _ := by
              have h12' : Integrable (fun x : X => 2 * ((Tf093.B (x + z) - Tf093.B x) * (h (x + z) - h x))) volume :=
                h12.const_mul 2
              have h1_12 : Integrable (fun x : X => (Tf093.B (x + z) - Tf093.B x) ^ 2 +
                  2 * ((Tf093.B (x + z) - Tf093.B x) * (h (x + z) - h x))) volume := h1.add h12'
              rw [integral_add h1_12 h2, integral_add h1 h12', integral_const_mul]
        rw [hinc]; ring
      · ring
    have hnc2 : Integrable (fun z : X => 2 * Tf093.nrCross Tf093.B h z) volume := hnc.const_mul 2
    have hnB_c : Integrable (fun z : X => Tf093E.nr 1 Tf093.B z + 2 * Tf093.nrCross Tf093.B h z) volume :=
      hnB.add hnc2
    rw [hpt]
    dsimp only
    rw [integral_add hnB_c hnh, integral_add hnB hnc2, integral_const_mul]
  have hfr : (∫ z : X, Tf093E.fr 1 f z) =
      (∫ z : X, Tf093E.fr 1 Tf093.B z) + 2 * (∫ z : X, Tf093.frCross Tf093.B h z) +
        (∫ z : X, Tf093E.fr 1 h z) := by
    have hfc2 := frCross_integrable_general hEh hEB
    have hsymm : (∫ z : X, Tf093.frCross h Tf093.B z) = ∫ z : X, Tf093.frCross Tf093.B h z := by
      have hpt : Tf093.frCross h Tf093.B = fun z => Tf093.frCross Tf093.B h (-z) := by
        funext z
        unfold Tf093.frCross Tf093E.kernel
        rw [norm_neg, Tf093.corrCross_symm_neg]
      rw [hpt]
      exact integral_neg_eq_self (Tf093.frCross Tf093.B h) volume
    have hpt : Tf093E.fr 1 f = fun z =>
        Tf093E.fr 1 Tf093.B z + Tf093.frCross Tf093.B h z + Tf093.frCross h Tf093.B z +
          Tf093E.fr 1 h z := by
      funext z; unfold Tf093E.fr Tf093.frCross
      split_ifs
      · have hB_sh := hEB.1.comp_measurePreserving (measurePreserving_add_right volume z)
        have hh_sh := hEh.1.comp_measurePreserving (measurePreserving_add_right volume z)
        have h1 := hEB.1.integrable_mul hB_sh
        have h2 := hEB.1.integrable_mul hh_sh
        have h3 := hEh.1.integrable_mul hB_sh
        have h4 := hEh.1.integrable_mul hh_sh
        have hcorr : Tf093E.corr f z = Tf093E.corr Tf093.B z + Tf093.corrCross Tf093.B h z +
            Tf093.corrCross h Tf093.B z + Tf093E.corr h z := by
          unfold Tf093E.corr Tf093.corrCross
          calc
            _ = ∫ x, (Tf093.B x * Tf093.B (x + z) + Tf093.B x * h (x + z) +
                  h x * Tf093.B (x + z) + h x * h (x + z)) := by
              congr 1; funext x; dsimp [h]; ring
            _ = _ := by
              have h1' : Integrable (fun x : X => Tf093.B x * Tf093.B (x + z)) volume := h1
              have h2' : Integrable (fun x : X => Tf093.B x * h (x + z)) volume := h2
              have h3' : Integrable (fun x : X => h x * Tf093.B (x + z)) volume := h3
              have h4' : Integrable (fun x : X => h x * h (x + z)) volume := h4
              have h12' : Integrable (fun x : X => Tf093.B x * Tf093.B (x + z) + Tf093.B x * h (x + z)) volume :=
                h1'.add h2'
              have h123' : Integrable (fun x : X => Tf093.B x * Tf093.B (x + z) + Tf093.B x * h (x + z) +
                  h x * Tf093.B (x + z)) volume := h12'.add h3'
              rw [integral_add h123' h4', integral_add h12' h3', integral_add h1' h2']
        rw [hcorr]; ring
      · ring
    have hfr12 : Integrable (fun z : X => Tf093E.fr 1 Tf093.B z + Tf093.frCross Tf093.B h z) volume :=
      hfrB.add hfc
    have hfr123 : Integrable (fun z : X => Tf093E.fr 1 Tf093.B z + Tf093.frCross Tf093.B h z +
        Tf093.frCross h Tf093.B z) volume := hfr12.add hfc2
    rw [hpt]
    dsimp only
    rw [integral_add hfr123 hfrh, integral_add hfr12 hfc2, integral_add hfrB hfc, hsymm]
    ring
  rw [hJf, hJB, hJh, harea, hnr, hfr]
  unfold Tf093.bilin
  ring

/-! ## Identifying bilin B h = ∫ V_B * h via δ → 0⁺ Cutoff DCT -/

/-- Exact cutoff identity for 0 < delta < 1:
    κ ∫ B h - (1/(2σ)) ∫_{delta < ‖z‖ < 1} |z|⁻³ incCross B h z + (1/σ) ∫_{1 < ‖z‖} |z|⁻³ corrCross B h z
      = ∫ x, ballFinitePart 3 R delta x * h x. -/
lemma bilin_cutoff_eq_ballFinitePart {h : X → ℝ} (hh : Tf093E.Espace h)
    {delta : ℝ} (hd : 0 < delta) (hd1 : delta < 1) :
    Tf093.κ * (∫ x : X, Tf093.B x * h x) -
      (∫ z : X, if delta < ‖z‖ ∧ ‖z‖ < 1 then Tf093E.kernel z * Tf093.incCross Tf093.B h z else 0) /
        (2 * Tf093.σ) +
      (∫ z : X, Tf093.frCross Tf093.B h z) / Tf093.σ =
    ∫ x : X, TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta x * h x := by
  have hEB := espace_B
  have hσ := Tf093.σ_pos
  have hann := Tf093.annulus_kernel_integral hd hd1
  -- Step 1: Integrability of the cutoff kernel pair (x, y) ↦ B y * 1_{delta < ‖x - y‖} * ‖x - y‖^(-3) * h x
  -- Bound: on ‖x - y‖ > delta, |x - y|^(-3) * B y is dominated by delta^(-3) * B y on ‖x‖ < 2R+1,
  -- and by 8 / ‖x‖^3 * B y on ‖x‖ ≥ 2R. In particular for fixed x, ∫_y |...| ≤ (delta^(-3) if ‖x‖ < 2R else 8/‖x‖^3) ∈ L²!
  have hker_row_bound : ∀ x : X,
      (∫ y : X, TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * Tf093.B y) =
        TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x := by
    intro x
    let G : X → ℝ := fun z => TfcTf000.AlphaZero.criticalCutoffKernel 3 delta z * Tf093.B (x - z)
    calc
      _ = ∫ y : X, G (x - y) := by congr 1; funext y; simp [G, sub_sub_cancel]
      _ = ∫ z : X, G z := integral_sub_left_eq_self G volume x
      _ = _ := by
        unfold TfcTf000.AlphaZero.cutoffBallIntegral
        change (∫ z : X, G z) =
          ∫ z : X, TfcTf000.AlphaZero.cutoffBallIntegrand 3 Tf093.R delta x z
        congr 1; funext z
        unfold G TfcTf000.AlphaZero.criticalCutoffKernel
          TfcTf000.AlphaZero.cutoffBallIntegrand Tf093.B
        by_cases hc : delta < ‖z‖
        · by_cases hb : ‖x - z‖ < Tf093.R
          · rw [indicator_of_mem (show z ∈ {z : X | delta < ‖z‖} from hc), if_pos hb, mul_one,
              indicator_of_mem (show z ∈ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R} from ⟨hc, hb⟩)]
          · rw [indicator_of_mem (show z ∈ {z : X | delta < ‖z‖} from hc),
              if_neg hb, mul_zero,
              indicator_of_notMem (show z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R} from fun h => hb h.2)]
        · rw [indicator_of_notMem (show z ∉ {z : X | delta < ‖z‖} from hc), zero_mul,
            indicator_of_notMem (show z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R} from fun h => hc h.1)]
  -- cutoffBallIntegral 3 R delta ∈ L²(X): bounded by delta^(-3) on ‖x‖ < 2R, and by σ * V_B x on ‖x‖ ≥ 2R.
  have hcbi_memLp : MemLp (TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta) 2 volume := by
    have hmeas : Measurable (TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta) := by
      have hprod : Measurable (fun p : X × X =>
          if delta < ‖p.2‖ ∧ ‖p.1 - p.2‖ < Tf093.R then ‖p.2‖ ^ (-(3 : ℝ)) else 0) :=
        Measurable.ite
          ((measurableSet_lt measurable_const measurable_snd.norm).inter
            (measurableSet_lt (measurable_fst.sub measurable_snd).norm measurable_const))
          (measurable_snd.norm.pow_const _) measurable_const
      have heq : TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta =
          fun x => ∫ z : X, if delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R then ‖z‖ ^ (-(3 : ℝ)) else 0 := by
        funext x; unfold TfcTf000.AlphaZero.cutoffBallIntegral TfcTf000.AlphaZero.cutoffBallIntegrand
        congr 1; funext z; simp [Set.indicator]
      rw [heq]
      exact hprod.stronglyMeasurable.integral_prod_right.measurable
    rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    have hball_int : Integrable ((closedBall (0 : X) (2 * Tf093.R)).indicator
        (fun _ : X => (delta ^ (-(3 : ℝ))) ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have hdom : Integrable (fun x : X =>
        (closedBall (0 : X) (2 * Tf093.R)).indicator (fun _ => (delta ^ (-(3 : ℝ))) ^ 2) x +
          Tf093.σ ^ 2 * ((1 - Tf093.B x) * (V_B x) ^ 2)) volume :=
      hball_int.add (V_B_ext_sq_integrable.const_mul _)
    refine hdom.mono' (hmeas.pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnn : 0 ≤ TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x := by
      unfold TfcTf000.AlphaZero.cutoffBallIntegral TfcTf000.AlphaZero.cutoffBallIntegrand
      exact integral_nonneg fun z => indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) z
    have hB_int : Integrable Tf093.B volume := by
      rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
    have hB_val : (∫ y : X, Tf093.B y) = 1 := by
      have hsq : (fun y : X => (Tf093.B y) ^ 2) = Tf093.B := by
        funext y; unfold Tf093.B; split_ifs <;> norm_num
      rw [← hsq]; exact Tf093.area_B
    by_cases h2R : ‖x‖ ≤ 2 * Tf093.R
    · have hle : TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x ≤ delta ^ (-(3 : ℝ)) := by
        rw [← hker_row_bound x]
        calc
          _ ≤ ∫ y : X, delta ^ (-(3 : ℝ)) * Tf093.B y := by
            refine integral_mono ?_ (hB_int.const_mul _) fun y => ?_
            · have h1_base : Integrable (TfcTf000.AlphaZero.cutoffBallIntegrand 3 Tf093.R delta x) volume :=
                TfcTf000.AlphaZero.cutoffBallIntegrand_integrable (N := 3) (R := Tf093.R) hd x
              have h1 := h1_base.comp_sub_left x
              refine h1.congr (.of_forall fun y => ?_)
              unfold TfcTf000.AlphaZero.criticalCutoffKernel
                TfcTf000.AlphaZero.cutoffBallIntegrand Tf093.B
              by_cases hc : delta < ‖x - y‖
              · by_cases hb : ‖y‖ < Tf093.R
                · simp [Set.indicator, hc, hb, sub_sub_cancel]
                · simp [Set.indicator, hc, hb, sub_sub_cancel]
              · simp [Set.indicator, hc, sub_sub_cancel]
            · unfold TfcTf000.AlphaZero.criticalCutoffKernel Tf093.B
              by_cases hc : delta < ‖x - y‖
              · rw [indicator_of_mem hc]
                by_cases hb : ‖y‖ < Tf093.R
                · rw [if_pos hb, mul_one, mul_one]
                  exact Real.rpow_le_rpow_of_nonpos hd hc.le (by norm_num)
                · rw [if_neg hb, mul_zero, mul_zero]
              · rw [indicator_of_notMem hc, zero_mul]
                split_ifs <;> positivity
          _ = delta ^ (-(3 : ℝ)) := by rw [integral_const_mul, hB_val, mul_one]
      rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h2R)]
      have h1 : (TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x) ^ 2 ≤
          (delta ^ (-(3 : ℝ))) ^ 2 := pow_le_pow_left₀ hnn hle 2
      have h2 : 0 ≤ Tf093.σ ^ 2 * ((1 - Tf093.B x) * (V_B x) ^ 2) := by
        have hB1 : 0 ≤ 1 - Tf093.B x := by unfold Tf093.B; split_ifs <;> norm_num
        positivity
      linarith
    · have hgt : Tf093.R < ‖x‖ := by linarith [Tf093.R_pos, not_le.mp h2R]
      have hle : TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x ≤ Tf093.σ * V_B x := by
        rw [← hker_row_bound x, V_B_eq_ext hgt.le]
        have hmul : Tf093.σ * ((1 / Tf093.σ) *
            ∫ y : X, if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0) =
            ∫ y : X, if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0 := by
          field_simp [hσ.ne']
        rw [hmul]
        refine integral_mono ?_ (ext_kernel_integrable hgt) fun y => ?_
        · have h1_base : Integrable (TfcTf000.AlphaZero.cutoffBallIntegrand 3 Tf093.R delta x) volume :=
            TfcTf000.AlphaZero.cutoffBallIntegrand_integrable (N := 3) (R := Tf093.R) hd x
          have h1 := h1_base.comp_sub_left x
          refine h1.congr (.of_forall fun y => ?_)
          unfold TfcTf000.AlphaZero.criticalCutoffKernel
            TfcTf000.AlphaZero.cutoffBallIntegrand Tf093.B
          by_cases hc : delta < ‖x - y‖
          · by_cases hb : ‖y‖ < Tf093.R <;> simp [Set.indicator, hc, hb, sub_sub_cancel]
          · simp [Set.indicator, hc, sub_sub_cancel]
        · unfold TfcTf000.AlphaZero.criticalCutoffKernel Tf093.B
          by_cases hc : delta < ‖x - y‖
          · rw [indicator_of_mem hc]
            by_cases hb : ‖y‖ < Tf093.R <;> simp [hb]
          · rw [indicator_of_notMem hc, zero_mul]
            split_ifs
            · exact Real.rpow_nonneg (norm_nonneg _) _
            · exact le_rfl
      have hBx : Tf093.B x = 0 := by unfold Tf093.B; exact if_neg (not_lt.mpr hgt.le)
      rw [hBx, sub_zero, one_mul]
      have h1 : (TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x) ^ 2 ≤
          Tf093.σ ^ 2 * (V_B x) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hnn hle 2
      have h2 : 0 ≤ (closedBall (0 : X) (2 * Tf093.R)).indicator
          (fun _ => (delta ^ (-(3 : ℝ))) ^ 2) x :=
        indicator_nonneg (fun _ _ => sq_nonneg _) x
      linarith
  -- Step 2: Product integrability of (x, z) ↦ 1_{delta < ‖z‖} * ‖z‖^(-3) * B (x - z) * h x
  -- Since for fixed x, ∫_z |...| = cutoffBallIntegral 3 R delta x * |h x| ∈ L¹(X)!
  let Fprod : X × X → ℝ := fun p =>
    TfcTf000.AlphaZero.criticalCutoffKernel 3 delta p.2 * Tf093.B (p.1 - p.2) * h p.1
  have hFprod_int : Integrable Fprod (volume.prod volume) := by
    have hB_meas : Measurable Tf093.B := by
      rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
    have hk_meas : Measurable (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta) :=
      (measurable_norm.pow_const _).indicator (measurableSet_lt measurable_const measurable_norm)
    have hmeas : AEStronglyMeasurable Fprod (volume.prod volume) :=
      ((hk_meas.comp measurable_snd).mul
        (hB_meas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable.mul
        hh.1.aestronglyMeasurable.comp_fst
    rw [integrable_prod_iff hmeas]
    constructor
    · refine .of_forall fun x => ?_
      have h1 := (TfcTf000.AlphaZero.cutoffBallIntegrand_integrable (N := 3)
        (R := Tf093.R) hd x).mul_const (h x)
      refine h1.congr (.of_forall fun z => ?_)
      dsimp [Fprod]
      unfold TfcTf000.AlphaZero.criticalCutoffKernel
        TfcTf000.AlphaZero.cutoffBallIntegrand Tf093.B
      by_cases hc : delta < ‖z‖
      · by_cases hb : ‖x - z‖ < Tf093.R <;> simp [Set.indicator, hc, hb]
      · simp [Set.indicator, hc]
    · have heq : (fun x : X => ∫ z : X, ‖Fprod (x, z)‖) =
          fun x => TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x * |h x| := by
        funext x
        have hpt : (fun z : X => ‖Fprod (x, z)‖) =
            fun z => TfcTf000.AlphaZero.cutoffBallIntegrand 3 Tf093.R delta x z * |h x| := by
          funext z
          dsimp [Fprod]
          rw [abs_mul]
          congr 1
          unfold TfcTf000.AlphaZero.criticalCutoffKernel
            TfcTf000.AlphaZero.cutoffBallIntegrand Tf093.B
          by_cases hc : delta < ‖z‖
          · by_cases hb : ‖x - z‖ < Tf093.R
            · rw [indicator_of_mem hc, if_pos hb, mul_one,
                indicator_of_mem (show z ∈ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R} from ⟨hc, hb⟩),
                abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
            · rw [indicator_of_mem hc, if_neg hb, mul_zero, abs_zero,
                indicator_of_notMem (show z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R} from fun h => hb h.2)]
          · rw [indicator_of_notMem hc, zero_mul, abs_zero,
              indicator_of_notMem (show z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R} from fun h => hc h.1)]
        rw [hpt, integral_mul_const]
        rfl
      rw [heq]
      exact hcbi_memLp.integrable_mul hh.1.abs
  -- Step 3: Fubini gives ∫ x, cutoffBallIntegral 3 R delta x * h x = ∫_{delta < ‖z‖} |z|⁻³ corrCross B h z
  have hFub : (∫ x : X, TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x * h x) =
      ∫ z : X, if delta < ‖z‖ then Tf093E.kernel z * Tf093.corrCross Tf093.B h z else 0 := by
    have hL : (∫ p : X × X, Fprod p ∂volume.prod volume) =
        ∫ x : X, TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x * h x := by
      rw [integral_prod _ hFprod_int]
      congr 1; funext x
      have hpt : (fun z : X => Fprod (x, z)) =
          fun z => TfcTf000.AlphaZero.cutoffBallIntegrand 3 Tf093.R delta x z * h x := by
        funext z; dsimp [Fprod]
        unfold TfcTf000.AlphaZero.criticalCutoffKernel
          TfcTf000.AlphaZero.cutoffBallIntegrand Tf093.B
        by_cases hc : delta < ‖z‖
        · by_cases hb : ‖x - z‖ < Tf093.R <;> simp [Set.indicator, hc, hb]
        · simp [Set.indicator, hc]
      rw [hpt, integral_mul_const]; rfl
    have hR : (∫ p : X × X, Fprod p ∂volume.prod volume) =
        ∫ z : X, if delta < ‖z‖ then Tf093E.kernel z * Tf093.corrCross Tf093.B h z else 0 := by
      rw [integral_prod_symm _ hFprod_int]
      congr 1; funext z
      dsimp [Fprod]
      unfold TfcTf000.AlphaZero.criticalCutoffKernel Tf093E.kernel Tf093.corrCross
      by_cases hc : delta < ‖z‖
      · rw [indicator_of_mem hc, if_pos hc]
        simp only [Nat.cast_ofNat]
        have h1 : (fun x : X => ‖z‖ ^ (-(3 : ℝ)) * Tf093.B (x - z) * h x) =
            fun x => ‖z‖ ^ (-(3 : ℝ)) * (Tf093.B (x - z) * h x) := by funext x; ring
        rw [h1, integral_const_mul]
        congr 1
        have hsh := integral_add_right_eq_self (μ := volume) (fun x : X => Tf093.B (x - z) * h x) z
        simpa [add_sub_cancel_right] using hsh.symm
      · rw [indicator_of_notMem hc, if_neg hc]
        simp
    rw [← hL, hR]
  -- Step 4: Split {delta < ‖z‖} into {delta < ‖z‖ < 1} and {1 < ‖z‖}, and relate incCross to corrCross
  have hcorr_int_all : Integrable (fun z : X =>
      if delta < ‖z‖ then Tf093E.kernel z * Tf093.corrCross Tf093.B h z else 0) volume := by
    refine hFprod_int.integral_prod_right.congr (.of_forall fun z => ?_)
    dsimp [Fprod]
    unfold TfcTf000.AlphaZero.criticalCutoffKernel Tf093E.kernel Tf093.corrCross
    by_cases hc : delta < ‖z‖
    · rw [indicator_of_mem hc, if_pos hc]
      simp only [Nat.cast_ofNat]
      have h1 : (fun x : X => ‖z‖ ^ (-(3 : ℝ)) * Tf093.B (x - z) * h x) =
          fun x => ‖z‖ ^ (-(3 : ℝ)) * (Tf093.B (x - z) * h x) := by funext x; ring
      rw [h1, integral_const_mul]
      congr 1
      have hsh := integral_add_right_eq_self (μ := volume) (fun x : X => Tf093.B (x - z) * h x) z
      simpa [add_sub_cancel_right] using hsh.symm
    · rw [indicator_of_notMem hc, if_neg hc]; simp
  have hfc := frCross_integrable_general hEB hh
  have hcorr_int_ann : Integrable (fun z : X =>
      if delta < ‖z‖ ∧ ‖z‖ < 1 then Tf093E.kernel z * Tf093.corrCross Tf093.B h z else 0)
      volume := by
    have hs : ∀ᵐ z : X ∂volume, ‖z‖ ≠ 1 := by
      rw [ae_iff]
      have he : {z : X | ¬ ‖z‖ ≠ 1} = Metric.sphere (0 : X) 1 := by ext z; simp
      rw [he, Measure.addHaar_sphere]
    refine (hcorr_int_all.sub hfc).congr ?_
    filter_upwards [hs] with z hz
    dsimp only [Pi.sub_apply]
    unfold Tf093.frCross
    by_cases h1 : 1 < ‖z‖
    · have hdlt : delta < ‖z‖ := hd1.trans h1
      rw [if_pos hdlt, if_pos h1, sub_self, if_neg (fun h => not_lt.mpr h.2.le h1)]
    · have hlt1 : ‖z‖ < 1 := lt_of_le_of_ne (not_lt.mp h1) hz
      rw [if_neg h1, sub_zero]
      by_cases hdl : delta < ‖z‖
      · rw [if_pos hdl, if_pos ⟨hdl, hlt1⟩]
      · rw [if_neg hdl, if_neg (fun h => hdl h.1)]
  have hsplit : (∫ z : X, if delta < ‖z‖ then Tf093E.kernel z * Tf093.corrCross Tf093.B h z else 0) =
      (∫ z : X, if delta < ‖z‖ ∧ ‖z‖ < 1 then Tf093E.kernel z * Tf093.corrCross Tf093.B h z else 0) +
        (∫ z : X, Tf093.frCross Tf093.B h z) := by
    have hs : ∀ᵐ z : X ∂volume, ‖z‖ ≠ 1 := by
      rw [ae_iff]
      have he : {z : X | ¬ ‖z‖ ≠ 1} = Metric.sphere (0 : X) 1 := by ext z; simp
      rw [he, Measure.addHaar_sphere]
    rw [← integral_add hcorr_int_ann hfc]
    refine integral_congr_ae ?_
    filter_upwards [hs] with z hz
    unfold Tf093.frCross
    by_cases h1 : 1 < ‖z‖
    · rw [if_pos (hd1.trans h1), if_neg (fun h => not_lt.mpr h.2.le h1), if_pos h1, zero_add]
    · have hlt1 : ‖z‖ < 1 := lt_of_le_of_ne (not_lt.mp h1) hz
      rw [if_neg h1, add_zero]
      by_cases hdl : delta < ‖z‖
      · rw [if_pos hdl, if_pos ⟨hdl, hlt1⟩]
      · rw [if_neg hdl, if_neg (fun h => hdl h.1)]
  -- Step 5: On delta < ‖z‖ < 1, incCross B h z = 2 ∫ B h - corrCross B h z - corrCross B h (-z)
  have hinc_eq : ∀ z : X, Tf093.incCross Tf093.B h z =
      2 * (∫ x : X, Tf093.B x * h x) - Tf093.corrCross Tf093.B h z -
        Tf093.corrCross Tf093.B h (-z) := by
    intro z
    have hB_sh := hEB.1.comp_measurePreserving (measurePreserving_add_right volume z)
    have hh_sh := hh.1.comp_measurePreserving (measurePreserving_add_right volume z)
    have h1 := hB_sh.integrable_mul hh_sh
    have h2 := hB_sh.integrable_mul hh.1
    have h3 := hEB.1.integrable_mul hh_sh
    have h4 := hEB.1.integrable_mul hh.1
    unfold Tf093.incCross Tf093.corrCross
    have hsh1 : (∫ x : X, Tf093.B (x + z) * h (x + z)) = ∫ x : X, Tf093.B x * h x :=
      integral_add_right_eq_self (fun x : X => Tf093.B x * h x) z
    have hsh2 : (∫ x : X, Tf093.B (x + z) * h x) = ∫ x : X, Tf093.B x * h (x + (-z)) := by
      have h0 := integral_add_right_eq_self (μ := volume) (fun x : X => Tf093.B x * h (x + (-z))) z
      simpa [add_assoc] using h0
    calc
      _ = ∫ x : X, (Tf093.B (x + z) * h (x + z) - Tf093.B (x + z) * h x -
            Tf093.B x * h (x + z) + Tf093.B x * h x) := by
        congr 1; funext x; ring
      _ = (∫ x, Tf093.B (x + z) * h (x + z)) - (∫ x, Tf093.B (x + z) * h x) -
            (∫ x, Tf093.B x * h (x + z)) + (∫ x, Tf093.B x * h x) := by
        have h1' : Integrable (fun x : X => Tf093.B (x + z) * h (x + z)) volume := h1
        have h2' : Integrable (fun x : X => Tf093.B (x + z) * h x) volume := h2
        have h3' : Integrable (fun x : X => Tf093.B x * h (x + z)) volume := h3
        have h4' : Integrable (fun x : X => Tf093.B x * h x) volume := h4
        have h12' : Integrable (fun x : X => Tf093.B (x + z) * h (x + z) - Tf093.B (x + z) * h x) volume :=
          h1'.sub h2'
        have h123' : Integrable (fun x : X => Tf093.B (x + z) * h (x + z) - Tf093.B (x + z) * h x -
            Tf093.B x * h (x + z)) volume := h12'.sub h3'
        rw [integral_add h123' h4', integral_sub h12' h3', integral_sub h1' h2']
      _ = _ := by rw [hsh1, hsh2]; ring
  have hcorr_neg_int : Integrable (fun z : X =>
      if delta < ‖z‖ ∧ ‖z‖ < 1 then Tf093E.kernel z * Tf093.corrCross Tf093.B h (-z) else 0)
      volume := by
    have hcomp := hcorr_int_ann.comp_neg
    refine hcomp.congr (.of_forall fun z => ?_)
    unfold Tf093E.kernel; simp [norm_neg]
  have hcorr_neg_eq : (∫ z : X, if delta < ‖z‖ ∧ ‖z‖ < 1
      then Tf093E.kernel z * Tf093.corrCross Tf093.B h (-z) else 0) =
      ∫ z : X, if delta < ‖z‖ ∧ ‖z‖ < 1
        then Tf093E.kernel z * Tf093.corrCross Tf093.B h z else 0 := by
    have hpt : (fun z : X => if delta < ‖z‖ ∧ ‖z‖ < 1
        then Tf093E.kernel z * Tf093.corrCross Tf093.B h (-z) else 0) =
        fun z => (fun w : X => if delta < ‖w‖ ∧ ‖w‖ < 1
          then Tf093E.kernel w * Tf093.corrCross Tf093.B h w else 0) (-z) := by
      funext z; unfold Tf093E.kernel; simp [norm_neg]
    rw [hpt]
    exact integral_neg_eq_self (fun w : X => if delta < ‖w‖ ∧ ‖w‖ < 1
      then Tf093E.kernel w * Tf093.corrCross Tf093.B h w else 0) volume
  have hinc_int : (∫ z : X, if delta < ‖z‖ ∧ ‖z‖ < 1
      then Tf093E.kernel z * Tf093.incCross Tf093.B h z else 0) =
      2 * Tf093.σ * Real.log (1 / delta) * (∫ x : X, Tf093.B x * h x) -
        2 * (∫ z : X, if delta < ‖z‖ ∧ ‖z‖ < 1
          then Tf093E.kernel z * Tf093.corrCross Tf093.B h z else 0) := by
    have h1_int : Integrable (fun z : X =>
        (2 * (∫ x : X, Tf093.B x * h x)) *
          {z : X | delta < ‖z‖ ∧ ‖z‖ < 1}.indicator Tf093E.kernel z) volume :=
      hann.1.const_mul _
    have hpt : (fun z : X => if delta < ‖z‖ ∧ ‖z‖ < 1
        then Tf093E.kernel z * Tf093.incCross Tf093.B h z else 0) =
        fun z => (2 * (∫ x : X, Tf093.B x * h x)) *
          {z : X | delta < ‖z‖ ∧ ‖z‖ < 1}.indicator Tf093E.kernel z -
          (if delta < ‖z‖ ∧ ‖z‖ < 1
            then Tf093E.kernel z * Tf093.corrCross Tf093.B h z else 0) -
          (if delta < ‖z‖ ∧ ‖z‖ < 1
            then Tf093E.kernel z * Tf093.corrCross Tf093.B h (-z) else 0) := by
      funext z
      by_cases hz : delta < ‖z‖ ∧ ‖z‖ < 1
      · rw [if_pos hz, if_pos hz, if_pos hz,
          indicator_of_mem (show z ∈ {z : X | delta < ‖z‖ ∧ ‖z‖ < 1} from hz), hinc_eq z]
        ring
      · rw [if_neg hz, if_neg hz, if_neg hz,
          indicator_of_notMem (show z ∉ {z : X | delta < ‖z‖ ∧ ‖z‖ < 1} from hz)]
        ring
    have h12_int : Integrable (fun z : X =>
        (2 * (∫ x : X, Tf093.B x * h x)) *
          {z : X | delta < ‖z‖ ∧ ‖z‖ < 1}.indicator Tf093E.kernel z -
          (if delta < ‖z‖ ∧ ‖z‖ < 1
            then Tf093E.kernel z * Tf093.corrCross Tf093.B h z else 0)) volume :=
      h1_int.sub hcorr_int_ann
    rw [hpt, integral_sub h12_int hcorr_neg_int,
      integral_sub h1_int hcorr_int_ann, integral_const_mul, hann.2, hcorr_neg_eq]
    ring
  -- Step 6: Expand RHS ∫ x, ballFinitePart 3 R delta x * h x
  have hRHS : (∫ x : X, TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta x * h x) =
      (Tf093.κ - Real.log (1 / delta)) * (∫ x : X, Tf093.B x * h x) +
        (1 / Tf093.σ) *
          (∫ x : X, TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x * h x) := by
    have hpt : (fun x : X => TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta x * h x) =
        fun x => (Tf093.κ - Real.log (1 / delta)) * (Tf093.B x * h x) +
          (1 / Tf093.σ) * (TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x * h x) := by
      funext x
      unfold TfcTf000.AlphaZero.ballFinitePart
      rw [Tf093.firstCoefficient_three, Tf093.sphereCoefficient_three]
      have hBi : TfcTf000.ballIndicator 3 Tf093.R x = Tf093.B x := by
        rw [← Tf093.unitRadius_three]; exact congrFun Tf093.ballTrial_three x
      rw [hBi]
      field_simp [hσ.ne']
      ring
    have ha : Integrable (fun x : X => (Tf093.κ - Real.log (1 / delta)) * (Tf093.B x * h x)) volume :=
      (hEB.1.integrable_mul hh.1).const_mul _
    have hb : Integrable (fun x : X => (1 / Tf093.σ) * (TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x * h x)) volume :=
      (hcbi_memLp.integrable_mul hh.1).const_mul _
    rw [hpt, integral_add ha hb, integral_const_mul, integral_const_mul]
  rw [hRHS, hFub, hsplit, hinc_int]
  field_simp [hσ.ne']
  ring

/-- Main bilinear identification: for any h ∈ Espace with Integrable (nr 1 h),
    bilin B h = ∫ x, V_B x * h x. -/
lemma bilin_B_eq_integral_V_B {h : X → ℝ} (hh : Tf093E.Espace h)
    (hnh : Integrable (Tf093E.nr 1 h) volume) :
    Tf093.bilin Tf093.B h = ∫ x : X, V_B x * h x := by
  have hEB := espace_B
  have hnc := nrCross_integrable_general hEB.1 hh.1 Tf093.nice_B.near hnh
  have hσ := Tf093.σ_pos
  -- Limit 1: LHS of bilin_cutoff_eq_ballFinitePart converges to bilin B h as delta → 0⁺.
  have ht_lhs : Tendsto (fun delta : ℝ =>
      Tf093.κ * (∫ x : X, Tf093.B x * h x) -
        (∫ z : X, if delta < ‖z‖ ∧ ‖z‖ < 1 then Tf093E.kernel z * Tf093.incCross Tf093.B h z else 0) /
          (2 * Tf093.σ) +
        (∫ z : X, Tf093.frCross Tf093.B h z) / Tf093.σ)
      (𝓝[>] (0 : ℝ)) (𝓝 (Tf093.bilin Tf093.B h)) := by
    have ht_nr : Tendsto (fun delta : ℝ =>
        ∫ z : X, if delta < ‖z‖ ∧ ‖z‖ < 1 then Tf093E.kernel z * Tf093.incCross Tf093.B h z else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ z : X, Tf093.nrCross Tf093.B h z)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖Tf093.nrCross Tf093.B h z‖)
        ?_ ?_ hnc.norm ?_
      · filter_upwards [self_mem_nhdsWithin] with delta hd
        have heq : (fun z : X => if delta < ‖z‖ ∧ ‖z‖ < 1
            then Tf093E.kernel z * Tf093.incCross Tf093.B h z else 0) =
            {z : X | delta < ‖z‖}.indicator (Tf093.nrCross Tf093.B h) := by
          funext z; unfold Tf093.nrCross
          by_cases h1 : delta < ‖z‖
          · rw [indicator_of_mem h1]
            by_cases h2 : ‖z‖ < 1
            · rw [if_pos ⟨h1, h2⟩, if_pos ⟨hd.trans h1, h2⟩]
            · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.2)]
          · rw [indicator_of_notMem h1, if_neg (fun h => h1 h.1)]
        rw [heq]
        exact hnc.aestronglyMeasurable.indicator (measurableSet_lt measurable_const measurable_norm)
      · filter_upwards [self_mem_nhdsWithin] with delta hd
        refine .of_forall fun z => ?_
        unfold Tf093.nrCross
        by_cases h1 : delta < ‖z‖ ∧ ‖z‖ < 1
        · rw [if_pos h1, if_pos ⟨hd.trans h1.1, h1.2⟩]
        · rw [if_neg h1, norm_zero]; exact norm_nonneg _
      · refine .of_forall fun z => ?_
        unfold Tf093.nrCross
        by_cases hz : 0 < ‖z‖ ∧ ‖z‖ < 1
        · rw [if_pos hz]
          refine tendsto_const_nhds.congr' ?_
          have hlt : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < ‖z‖ :=
            (gt_mem_nhds hz.1).filter_mono nhdsWithin_le_nhds
          filter_upwards [hlt] with delta hdl
          rw [if_pos ⟨hdl, hz.2⟩]
        · rw [if_neg hz]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with delta hd
          rw [if_neg (fun h => hz ⟨hd.trans h.1, h.2⟩)]
    unfold Tf093.bilin
    exact (tendsto_const_nhds.sub (ht_nr.div_const (2 * Tf093.σ))).add tendsto_const_nhds
  -- Limit 2: RHS ∫ x, ballFinitePart 3 R delta x * h x converges to ∫ x, V_B x * h x as delta → 0⁺.
  -- Dominating L² function: bound_in x on ‖x‖ < R, V_B x on ‖x‖ > R.
  let bound_in : X → ℝ := fun x =>
    (|Tf093.κ| + |Real.log (2 * Tf093.R)|) * Tf093.B x +
      Tf093.B x * |Real.log (Tf093.R - ‖x‖)| +
      (1 / 2) * (Tf093.B x * |Real.log (Tf093.R ^ 2 - ‖x‖ ^ 2)|)
  have hbound_in_memLp : MemLp bound_in 2 volume := by
    have hB_mem : MemLp Tf093.B 2 volume := hEB.1
    have hB_meas : Measurable Tf093.B := by
      rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
    have h1_mem : MemLp (fun x : X => Tf093.B x * |Real.log (Tf093.R - ‖x‖)|) 2 volume := by
      have hm : Measurable (fun x : X => Tf093.B x * |Real.log (Tf093.R - ‖x‖)|) :=
        hB_meas.mul ((measurable_const.sub measurable_norm).log.abs)
      rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
      have hrp := Tf093.radial_rpow_integrable_ball (p := -(1 : ℝ) / 2) (by norm_num)
      have hB_int : Integrable Tf093.B volume := by
        rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
      have hdom : Integrable (fun x : X =>
          32 * (Tf093.B x * (Tf093.R - ‖x‖) ^ (-(1 : ℝ) / 2)) +
            2 * (Real.log (Tf093.R + 1)) ^ 2 * Tf093.B x) volume :=
        (hrp.const_mul 32).add (hB_int.const_mul _)
      refine hdom.mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : ‖x‖ < Tf093.R
      · have hBx : Tf093.B x = 1 := by unfold Tf093.B; exact if_pos hx
        rw [hBx, one_mul, one_mul, mul_one]
        have ht : 0 < Tf093.R - ‖x‖ := sub_pos.mpr hx
        have habs := Tf093.abs_log_le_const_add_rpow (L := Tf093.R + 1) ht
          (by linarith [norm_nonneg x]) (by linarith [Tf093.R_pos])
        have hsq : |Real.log (Tf093.R - ‖x‖)| ^ 2 ≤
            2 * (4 * (Tf093.R - ‖x‖) ^ (-(1 : ℝ) / 4)) ^ 2 + 2 * (Real.log (Tf093.R + 1)) ^ 2 := by
          have h0 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          nlinarith [sq_nonneg (4 * (Tf093.R - ‖x‖) ^ (-(1 : ℝ) / 4) - Real.log (Tf093.R + 1))]
        have hr2 : ((Tf093.R - ‖x‖) ^ (-(1 : ℝ) / 4)) ^ 2 = (Tf093.R - ‖x‖) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
        calc
          |Real.log (Tf093.R - ‖x‖)| ^ 2 ≤ _ := hsq
          _ = 32 * ((Tf093.R - ‖x‖) ^ (-(1 : ℝ) / 4)) ^ 2 + 2 * (Real.log (Tf093.R + 1)) ^ 2 := by
            ring
          _ = _ := by rw [hr2]
      · have hBx : Tf093.B x = 0 := by unfold Tf093.B; exact if_neg hx
        rw [hBx]; simp
    have h2_mem : MemLp (fun x : X => Tf093.B x * |Real.log (Tf093.R ^ 2 - ‖x‖ ^ 2)|) 2 volume := by
      have hm : Measurable (fun x : X => Tf093.B x * |Real.log (Tf093.R ^ 2 - ‖x‖ ^ 2)|) :=
        hB_meas.mul ((measurable_const.sub (measurable_norm.pow_const 2)).log.abs)
      have hdom_mem : MemLp (fun x : X =>
          Tf093.B x * |Real.log (Tf093.R - ‖x‖)| +
            (|Real.log (2 * Tf093.R)| + |Real.log Tf093.R|) * Tf093.B x) 2 volume :=
        h1_mem.add (hB_mem.const_mul _)
      refine hdom_mem.mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
      by_cases hx : ‖x‖ < Tf093.R
      · have hBx : Tf093.B x = 1 := by unfold Tf093.B; exact if_pos hx
        rw [hBx, one_mul, one_mul, mul_one, Real.norm_eq_abs, abs_abs]
        have hfac : Tf093.R ^ 2 - ‖x‖ ^ 2 = (Tf093.R - ‖x‖) * (Tf093.R + ‖x‖) := by ring
        rw [hfac, Real.log_mul (sub_pos.mpr hx).ne' (by linarith [Tf093.R_pos, norm_nonneg x])]
        have htri := abs_add_le (Real.log (Tf093.R - ‖x‖)) (Real.log (Tf093.R + ‖x‖))
        have hlog2 : |Real.log (Tf093.R + ‖x‖)| ≤ |Real.log (2 * Tf093.R)| + |Real.log Tf093.R| := by
          have hlo : Real.log Tf093.R ≤ Real.log (Tf093.R + ‖x‖) :=
            Real.log_le_log Tf093.R_pos (by linarith [norm_nonneg x])
          have hhi : Real.log (Tf093.R + ‖x‖) ≤ Real.log (2 * Tf093.R) :=
            Real.log_le_log (by linarith [Tf093.R_pos, norm_nonneg x]) (by linarith)
          rw [abs_le]; constructor <;>
            linarith [le_abs_self (Real.log (2 * Tf093.R)), neg_le_abs (Real.log Tf093.R),
              abs_nonneg (Real.log (2 * Tf093.R)), abs_nonneg (Real.log Tf093.R)]
        linarith
      · have hBx : Tf093.B x = 0 := by unfold Tf093.B; exact if_neg hx
        rw [hBx]; simp
    exact ((hB_mem.const_mul _).add h1_mem).add (h2_mem.const_mul _)
  let V_dom : X → ℝ := fun x => bound_in x + (1 - Tf093.B x) * V_B x
  have hVdom_memLp : MemLp V_dom 2 volume := by
    have hB_meas : Measurable Tf093.B := by
      rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
    have hext_mem : MemLp (fun x : X => (1 - Tf093.B x) * V_B x) 2 volume := by
      have hm_ext : AEStronglyMeasurable (fun x : X => (1 - Tf093.B x) * V_B x) volume :=
        (measurable_const.sub hB_meas).aestronglyMeasurable.mul V_B_aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq hm_ext]
      refine V_B_ext_sq_integrable.congr (.of_forall fun x => ?_)
      dsimp only
      by_cases hx : ‖x‖ < Tf093.R
      · have hBx : Tf093.B x = 1 := by unfold Tf093.B; exact if_pos hx
        rw [hBx]; ring
      · have hBx : Tf093.B x = 0 := by unfold Tf093.B; exact if_neg hx
        rw [hBx]; ring
    exact hbound_in_memLp.add hext_mem
  have hdom_int : Integrable (fun x : X => V_dom x * |h x|) volume :=
    hVdom_memLp.integrable_mul hh.1.abs
  have ht_rhs : Tendsto (fun delta : ℝ =>
      ∫ x : X, TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta x * h x)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : X, V_B x * h x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => V_dom x * |h x|)
      ?_ ?_ hdom_int ?_
    · filter_upwards [self_mem_nhdsWithin] with delta hd
      have hmeas_cbi : Measurable (TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta) := by
        have hprod : Measurable (fun p : X × X =>
            if delta < ‖p.2‖ ∧ ‖p.1 - p.2‖ < Tf093.R then ‖p.2‖ ^ (-(3 : ℝ)) else 0) :=
          Measurable.ite
            ((measurableSet_lt measurable_const measurable_snd.norm).inter
              (measurableSet_lt (measurable_fst.sub measurable_snd).norm measurable_const))
            (measurable_snd.norm.pow_const _) measurable_const
        have heq : TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta =
            fun x => ∫ z : X, if delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R then ‖z‖ ^ (-(3 : ℝ)) else 0 := by
          funext x; unfold TfcTf000.AlphaZero.cutoffBallIntegral
            TfcTf000.AlphaZero.cutoffBallIntegrand
          congr 1; funext z; simp [Set.indicator]
        rw [heq]
        exact hprod.stronglyMeasurable.integral_prod_right.measurable
      have hB_meas : Measurable Tf093.B := by
        rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
      have hbfp_meas : Measurable (TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta) := by
        have hpt : TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta =
            fun x => (Tf093.κ - Real.log (1 / delta)) * Tf093.B x +
              (1 / Tf093.σ) * TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x := by
          funext x
          unfold TfcTf000.AlphaZero.ballFinitePart
          rw [Tf093.firstCoefficient_three, Tf093.sphereCoefficient_three]
          have hBi : TfcTf000.ballIndicator 3 Tf093.R x = Tf093.B x := by
            rw [← Tf093.unitRadius_three]; exact congrFun Tf093.ballTrial_three x
          rw [hBi]; field_simp [hσ.ne']; ring
        rw [hpt]
        exact (hB_meas.const_mul _).add (hmeas_cbi.const_mul _)
      exact hbfp_meas.aestronglyMeasurable.mul hh.1.aestronglyMeasurable
    · have hsmall : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < Tf093.R :=
        (gt_mem_nhds Tf093.R_pos).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hsmall] with delta hd hdR
      have hsphere : ∀ᵐ x : X ∂volume, ‖x‖ ≠ Tf093.R := by
        rw [ae_iff]
        have he : {x : X | ¬ ‖x‖ ≠ Tf093.R} = Metric.sphere (0 : X) Tf093.R := by ext x; simp
        rw [he, Measure.addHaar_sphere]
      filter_upwards [hsphere] with x hx_ne
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases hx : ‖x‖ < Tf093.R
      · have hBx : Tf093.B x = 1 := by unfold Tf093.B; exact if_pos hx
        dsimp [V_dom, bound_in]
        rw [hBx, sub_self, zero_mul, add_zero, mul_one, one_mul, one_mul]
        by_cases hclear : delta < Tf093.R - ‖x‖
        · rw [TfcTf000.AlphaZero.ballFinitePart_interior (N := 3) (by decide)
            Tf093.R_pos hd hx hclear, Tf093.firstCoefficient_three]
          have h1 := abs_add_le Tf093.κ (Real.log (Tf093.R ^ 2 - ‖x‖ ^ 2) / 2)
          rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
          linarith [abs_nonneg (Real.log (2 * Tf093.R)), abs_nonneg (Real.log (Tf093.R - ‖x‖))]
        · have hge : Tf093.R - ‖x‖ ≤ delta := not_lt.mp hclear
          have hBi : TfcTf000.ballIndicator 3 Tf093.R x = 1 := by
            rw [← Tf093.unitRadius_three]
            change TfcTf000.AlphaZero.ballTrial 3 x = 1
            rw [Tf093.ballTrial_three]; exact hBx
          have hbfp : TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta x =
              Tf093.κ + (TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x -
                Tf093.σ * Real.log (1 / delta)) / Tf093.σ := by
            unfold TfcTf000.AlphaZero.ballFinitePart
            rw [Tf093.firstCoefficient_three, Tf093.sphereCoefficient_three, hBi, mul_one, mul_one]
          have hnn : 0 ≤ TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x := by
            unfold TfcTf000.AlphaZero.cutoffBallIntegral TfcTf000.AlphaZero.cutoffBallIntegrand
            exact integral_nonneg fun z =>
              indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) z
          have hup : TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x ≤
              Tf093.σ * (Real.log (2 * Tf093.R) - Real.log delta) := by
            have h0lt : ‖(0 : X)‖ < 2 * Tf093.R := by rw [norm_zero]; linarith [Tf093.R_pos]
            have hcl2 : delta < 2 * Tf093.R - ‖(0 : X)‖ := by
              rw [norm_zero, sub_zero]; linarith [Tf093.R_pos]
            have hbig := TfcTf000.AlphaZero.cutoffBallIntegral_exact (N := 3) (by decide)
              (by linarith [Tf093.R_pos] : 0 < 2 * Tf093.R) hd h0lt hcl2
            rw [Tf093.sphereCoefficient_three, norm_zero, zero_pow (by decide), sub_zero,
              Real.log_pow] at hbig
            have hbig' : TfcTf000.AlphaZero.cutoffBallIntegral 3 (2 * Tf093.R) delta 0 =
                Tf093.σ * (Real.log (2 * Tf093.R) - Real.log delta) := by
              rw [hbig]; push_cast; ring
            rw [← hbig']
            refine integral_mono
              (TfcTf000.AlphaZero.cutoffBallIntegrand_integrable (N := 3) hd x)
              (TfcTf000.AlphaZero.cutoffBallIntegrand_integrable (N := 3) hd 0) fun z => ?_
            unfold TfcTf000.AlphaZero.cutoffBallIntegrand
            by_cases hz : delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R
            · have hz2 : delta < ‖z‖ ∧ ‖(0 : X) - z‖ < 2 * Tf093.R := by
                refine ⟨hz.1, ?_⟩
                rw [zero_sub, norm_neg]
                have htri := norm_sub_norm_le z x
                rw [norm_sub_rev] at htri
                linarith
              rw [indicator_of_mem (show z ∈ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R} from hz),
                indicator_of_mem (show z ∈ {z : X | delta < ‖z‖ ∧ ‖(0 : X) - z‖ < 2 * Tf093.R} from hz2)]
            · rw [indicator_of_notMem (show z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R} from hz)]
              exact indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) z
          have hlog_inv : Real.log (1 / delta) = -Real.log delta := by
            rw [one_div, Real.log_inv]
          have hlo_bfp : Tf093.κ + Real.log (Tf093.R - ‖x‖) ≤
              TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta x := by
            rw [hbfp, hlog_inv]
            have h1 : Real.log (Tf093.R - ‖x‖) ≤ Real.log delta :=
              Real.log_le_log (sub_pos.mpr hx) hge
            have h2 : Real.log delta ≤
                (TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x -
                  Tf093.σ * (-Real.log delta)) / Tf093.σ := by
              rw [le_div_iff₀ hσ]; nlinarith
            linarith
          have hhi_bfp : TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta x ≤
              Tf093.κ + Real.log (2 * Tf093.R) := by
            rw [hbfp, hlog_inv]
            have h2 : (TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x -
                Tf093.σ * (-Real.log delta)) / Tf093.σ ≤ Real.log (2 * Tf093.R) := by
              rw [div_le_iff₀ hσ]; linarith
            linarith
          rw [abs_le]
          constructor
          · linarith [neg_le_abs Tf093.κ, neg_le_abs (Real.log (Tf093.R - ‖x‖)),
              abs_nonneg (Real.log (2 * Tf093.R)), abs_nonneg (Real.log (Tf093.R ^ 2 - ‖x‖ ^ 2))]
          · linarith [le_abs_self Tf093.κ, le_abs_self (Real.log (2 * Tf093.R)),
              abs_nonneg (Real.log (Tf093.R - ‖x‖)), abs_nonneg (Real.log (Tf093.R ^ 2 - ‖x‖ ^ 2))]
      · have hgt : Tf093.R < ‖x‖ := lt_of_le_of_ne (not_lt.mp hx) hx_ne.symm
        have hBx : Tf093.B x = 0 := by unfold Tf093.B; exact if_neg hx
        have hBi : TfcTf000.ballIndicator 3 Tf093.R x = 0 := by
          rw [← Tf093.unitRadius_three]
          change TfcTf000.AlphaZero.ballTrial 3 x = 0
          rw [Tf093.ballTrial_three]; exact hBx
        have hbfp : TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta x =
            (1 / Tf093.σ) * TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x := by
          unfold TfcTf000.AlphaZero.ballFinitePart
          rw [Tf093.firstCoefficient_three, Tf093.sphereCoefficient_three, hBi]
          field_simp [hσ.ne']; ring
        have hnn : 0 ≤ TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta x := by
          rw [hbfp]
          refine mul_nonneg (by positivity) (integral_nonneg fun z => ?_)
          unfold TfcTf000.AlphaZero.cutoffBallIntegrand
          exact indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) z
        have hle : TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta x ≤ V_B x := by
          rw [hbfp, V_B_eq_ext hgt.le]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hshift : (∫ y : X, if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0) =
              ∫ z : X, if ‖x - z‖ < Tf093.R then ‖z‖ ^ (-(3 : ℝ)) else 0 := by
            let g : X → ℝ := fun z => if ‖x - z‖ < Tf093.R then ‖z‖ ^ (-(3 : ℝ)) else 0
            have h1 : (fun y : X => if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0) =
                fun y => g (x - y) := by funext y; simp [g, sub_sub_cancel]
            rw [h1, integral_sub_left_eq_self g volume x]
          rw [hshift]
          have hint_ext : Integrable (fun z : X =>
              if ‖x - z‖ < Tf093.R then ‖z‖ ^ (-(3 : ℝ)) else 0) volume := by
            have h1 := (ext_kernel_integrable hgt).comp_sub_left x
            refine h1.congr (.of_forall fun z => ?_); simp [sub_sub_cancel]
          refine integral_mono
            (TfcTf000.AlphaZero.cutoffBallIntegrand_integrable (N := 3) hd x) hint_ext fun z => ?_
          unfold TfcTf000.AlphaZero.cutoffBallIntegrand
          by_cases hz : delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R
          · rw [indicator_of_mem (show z ∈ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R} from hz),
              if_pos hz.2]
            simp only [Nat.cast_ofNat, le_rfl]
          · rw [indicator_of_notMem (show z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R} from hz)]
            split_ifs
            · exact Real.rpow_nonneg (norm_nonneg z) _
            · exact le_rfl
        rw [abs_of_nonneg hnn]
        dsimp [V_dom, bound_in]
        rw [hBx]
        linarith
    · have hsphere : ∀ᵐ x : X ∂volume, ‖x‖ ≠ Tf093.R := by
        rw [ae_iff]
        have he : {x : X | ¬ ‖x‖ ≠ Tf093.R} = Metric.sphere (0 : X) Tf093.R := by ext x; simp
        rw [he, Measure.addHaar_sphere]
      filter_upwards [hsphere] with x hx_ne
      by_cases hx : ‖x‖ < Tf093.R
      · rw [V_B_eq_K hx]
        refine tendsto_const_nhds.congr' ?_
        have hcl : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < Tf093.R - ‖x‖ :=
          (gt_mem_nhds (sub_pos.mpr hx)).filter_mono nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin, hcl] with delta hd hclear
        rw [TfcTf000.AlphaZero.ballFinitePart_interior (N := 3) (by decide)
          Tf093.R_pos hd hx hclear, Tf093.firstCoefficient_three]
        rfl
      · have hgt : Tf093.R < ‖x‖ := lt_of_le_of_ne (not_lt.mp hx) hx_ne.symm
        rw [V_B_eq_ext hgt.le]
        have hBx : Tf093.B x = 0 := by unfold Tf093.B; exact if_neg hx
        have hBi : TfcTf000.ballIndicator 3 Tf093.R x = 0 := by
          rw [← Tf093.unitRadius_three]
          change TfcTf000.AlphaZero.ballTrial 3 x = 0
          rw [Tf093.ballTrial_three]; exact hBx
        -- For delta < ‖x‖ - R, every y with ‖y‖ < R automatically has ‖x - y‖ > delta!
        refine tendsto_const_nhds.congr' ?_
        have hcl : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < ‖x‖ - Tf093.R :=
          (gt_mem_nhds (sub_pos.mpr hgt)).filter_mono nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin, hcl] with delta hd hclear
        have hbfp : TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta x =
            (1 / Tf093.σ) * TfcTf000.AlphaZero.cutoffBallIntegral 3 Tf093.R delta x := by
          unfold TfcTf000.AlphaZero.ballFinitePart
          rw [Tf093.firstCoefficient_three, Tf093.sphereCoefficient_three, hBi]
          field_simp [hσ.ne']; ring
        rw [hbfp]
        congr 1; congr 1
        have hshift : (∫ y : X, if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0) =
            ∫ z : X, if ‖x - z‖ < Tf093.R then ‖z‖ ^ (-(3 : ℝ)) else 0 := by
          let g : X → ℝ := fun z => if ‖x - z‖ < Tf093.R then ‖z‖ ^ (-(3 : ℝ)) else 0
          have h1 : (fun y : X => if ‖y‖ < Tf093.R then ‖x - y‖ ^ (-(3 : ℝ)) else 0) =
              fun y => g (x - y) := by funext y; simp [g, sub_sub_cancel]
          rw [h1, integral_sub_left_eq_self g volume x]
        rw [hshift]
        unfold TfcTf000.AlphaZero.cutoffBallIntegral TfcTf000.AlphaZero.cutoffBallIntegrand
        congr 1; funext z
        by_cases hz : ‖x - z‖ < Tf093.R
        · have hdl : delta < ‖z‖ := by
            have htri := norm_sub_norm_le x z
            linarith
          rw [if_pos hz,
            indicator_of_mem (show z ∈ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R} from ⟨hdl, hz⟩)]
          simp only [Nat.cast_ofNat]
        · rw [if_neg hz,
            indicator_of_notMem (show z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < Tf093.R} from fun h => hz h.2)]
  -- Match LHS and RHS on 0 < delta < 1 and apply uniqueness of limits.
  have hmatch : ∀ᶠ delta in 𝓝[>] (0 : ℝ),
      (Tf093.κ * (∫ x : X, Tf093.B x * h x) -
        (∫ z : X, if delta < ‖z‖ ∧ ‖z‖ < 1 then Tf093E.kernel z * Tf093.incCross Tf093.B h z else 0) /
          (2 * Tf093.σ) +
        (∫ z : X, Tf093.frCross Tf093.B h z) / Tf093.σ) =
      ∫ x : X, TfcTf000.AlphaZero.ballFinitePart 3 Tf093.R delta x * h x := by
    have hlt1 : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < 1 :=
      (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hlt1] with delta hd hd1
    exact bilin_cutoff_eq_ballFinitePart hh hd hd1
  exact tendsto_nhds_unique ht_lhs (ht_rhs.congr' (hmatch.mono fun _ h => h.symm))

/-- Exact expansion of J around B for any admissible f ∈ A. -/
lemma J_expand_around_B {f : X → ℝ} (hf : Tf093.A f) :
    Tf093.J f = Tf093.J Tf093.B + 2 * (∫ x : X, V_B x * (f x - Tf093.B x)) +
      Tf093.J (fun x => f x - Tf093.B x) := by
  have hEf := espace_of_A hf
  have hEB := espace_B
  have hEh := espace_sub hEf hEB
  have hnh := nr_integrable_sub hEf.1 hEB.1 (nr_integrable_of_A hf) Tf093.nice_B.near
  rw [J_expand_bilin hf, bilin_B_eq_integral_V_B hEh hnh]

/-! ## Quadratic Upper Bound on J (f - B) -/

/-- For any h ∈ Espace with Integrable (nr 1 h),
    J h ≤ -(H h).toReal / (2 * σ) + C₂ * ∫ x, W x * (h x)². -/
lemma J_sub_B_upper :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ h : X → ℝ, Tf093E.Espace h → Integrable (Tf093E.nr 1 h) volume →
      Tf093.J h ≤ -(Tf093.H h).toReal / (2 * Tf093.σ) + C₂ * ∫ x : X, Tf093.W x * (h x) ^ 2 := by
  let I_rw : ℝ := ∫ y : X, Tf093E.rw_inv y
  have hIrw_nn : 0 ≤ I_rw := integral_nonneg fun y => by unfold Tf093E.rw_inv; positivity
  have hσ := Tf093.σ_pos
  refine ⟨|Tf093.κ| + 4 + (2 / Tf093.σ) * I_rw + 1, by positivity, fun h hh hnh => ?_⟩
  have hW_int : Integrable (fun x : X => Tf093.W x * (h x) ^ 2) volume := by
    refine hh.2.congr (.of_forall fun x => ?_)
    unfold Tf093.W; ring
  have hW_ge1 : ∀ x : X, 1 ≤ Tf093.W x := by
    intro x; unfold Tf093.W
    have : 0 ≤ Real.log (2 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
    linarith
  have harea_le : Tf093.area h ≤ ∫ x : X, Tf093.W x * (h x) ^ 2 := by
    unfold Tf093.area
    refine integral_mono hh.1.integrable_sq hW_int fun x => ?_
    nlinarith [hW_ge1 x, sq_nonneg (h x)]
  have harea_nn : 0 ≤ Tf093.area h := integral_nonneg fun x => sq_nonneg (h x)
  have hW_nn : 0 ≤ ∫ x : X, Tf093.W x * (h x) ^ 2 :=
    integral_nonneg fun x => mul_nonneg (by linarith [hW_ge1 x]) (sq_nonneg (h x))
  -- Bound ∫ fr 1 h = ∫ far h h ≤ 2 * ∫ major h
  have hfr_le : (∫ z : X, Tf093E.fr 1 h z) ≤
      (4 * Tf093.σ + 2 * I_rw) * ∫ x : X, Tf093.W x * (h x) ^ 2 := by
    rw [← Tf093E.far_eq hh]
    have hm_int := Tf093E.major_int hh
    have hms_int := integrable_swap_iff.mpr hm_int
    have hstep1 : (∫ z : X × X, Tf093E.far h h z ∂(volume.prod volume)) ≤
        2 * ∫ z : X × X, Tf093E.major h z ∂(volume.prod volume) := by
      calc
        _ ≤ ∫ z : X × X, (Tf093E.major h z + Tf093E.major h z.swap) ∂(volume.prod volume) := by
          refine integral_mono (Tf093E.far_int hh hh) (hm_int.add hms_int) fun z => ?_
          exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using Tf093E.far_bound h h z)
        _ = (∫ z, Tf093E.major h z ∂(volume.prod volume)) +
              (∫ z, Tf093E.major h z.swap ∂(volume.prod volume)) := integral_add hm_int hms_int
        _ = 2 * ∫ z, Tf093E.major h z ∂(volume.prod volume) := by
          rw [integral_prod_swap]; ring
    have hmaj_eq : (∫ z : X × X, Tf093E.major h z ∂(volume.prod volume)) =
        (∫ z : X × X, Tf093E.Rmain h z ∂(volume.prod volume)) +
          Tf093.area h * I_rw := by
      unfold Tf093E.major
      rw [integral_add (Tf093E.rmain_int hh) (hh.1.integrable_sq.mul_prod Tf093E.rw_inv_int),
        integral_prod_mul (fun x => h x ^ 2) Tf093E.rw_inv]
      rfl
    have hrmain_le : (∫ z : X × X, Tf093E.Rmain h z ∂(volume.prod volume)) ≤
        2 * Tf093.σ * ∫ x : X, Tf093.W x * (h x) ^ 2 := by
      rw [integral_prod _ (Tf093E.rmain_int hh)]
      have hfib : ∀ x : X, (∫ y : X, Tf093E.Rmain h (x, y)) =
          Tf093.σ * (2 * (Tf093.W x * h x ^ 2) - h x ^ 2) := by
        intro x
        change (∫ y : X, h x ^ 2 * Tf093E.rk (Tf093E.rwgt x ^ 2) ‖x - y‖) = _
        rw [integral_const_mul,
          integral_sub_left_eq_self (fun z : X => Tf093E.rk (Tf093E.rwgt x ^ 2) ‖z‖) volume x,
          (Tf093E.rk_math (Tf093E.rkZ x)).2, Tf093E.sphere_factor, Real.log_pow]
        have hσeq : Tf093.σ = Tf093E.σ := rfl
        rw [← hσeq]
        unfold Tf093.W Tf093E.rwgt
        norm_num
        ring
      simp_rw [hfib]
      rw [integral_const_mul, integral_sub (hW_int.const_mul 2) hh.1.integrable_sq,
        integral_const_mul]
      have hsq_nn : 0 ≤ ∫ a : X, h a ^ 2 := harea_nn
      nlinarith
    calc
      (∫ z : X × X, Tf093E.far h h z ∂(volume.prod volume))
        ≤ 2 * ((2 * Tf093.σ * ∫ x : X, Tf093.W x * (h x) ^ 2) + Tf093.area h * I_rw) := by
          rw [hmaj_eq] at hstep1; linarith
      _ ≤ 2 * ((2 * Tf093.σ * ∫ x : X, Tf093.W x * (h x) ^ 2) +
            (∫ x : X, Tf093.W x * (h x) ^ 2) * I_rw) := by
          have := mul_le_mul_of_nonneg_right harea_le hIrw_nn
          linarith
      _ = (4 * Tf093.σ + 2 * I_rw) * ∫ x : X, Tf093.W x * (h x) ^ 2 := by ring
  unfold Tf093.J
  have h1 : Tf093.κ * Tf093.area h ≤ |Tf093.κ| * ∫ x : X, Tf093.W x * (h x) ^ 2 := by
    calc
      Tf093.κ * Tf093.area h ≤ |Tf093.κ| * Tf093.area h :=
        mul_le_mul_of_nonneg_right (le_abs_self _) harea_nn
      _ ≤ |Tf093.κ| * ∫ x : X, Tf093.W x * (h x) ^ 2 :=
        mul_le_mul_of_nonneg_left harea_le (abs_nonneg _)
  have h2 : (∫ z : X, Tf093E.fr 1 h z) / Tf093.σ ≤
      (4 + (2 / Tf093.σ) * I_rw) * ∫ x : X, Tf093.W x * (h x) ^ 2 := by
    rw [div_le_iff₀ hσ]
    calc
      (∫ z : X, Tf093E.fr 1 h z) ≤ (4 * Tf093.σ + 2 * I_rw) * ∫ x : X, Tf093.W x * (h x) ^ 2 :=
        hfr_le
      _ = (4 + (2 / Tf093.σ) * I_rw) * (∫ x : X, Tf093.W x * (h x) ^ 2) * Tf093.σ := by
        field_simp [hσ.ne']
  have hneg : -(Tf093.H h).toReal / (2 * Tf093.σ) = -((Tf093.H h).toReal / (2 * Tf093.σ)) := by
    ring
  rw [hneg]
  change Tf093.κ * Tf093.area h - (Tf093.H h).toReal / (2 * Tf093.σ) +
      (∫ z : X, Tf093E.fr 1 h z) / Tf093.σ ≤ _
  nlinarith [hW_nn]

end Tf095
