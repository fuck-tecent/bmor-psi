import Mathlib

open scoped ENNReal NNReal
open MeasureTheory Set Metric

namespace StripUnitBallPenaltyAux

private abbrev X3 := EuclideanSpace ℝ (Fin 3)

private lemma finrank_X3 : Module.finrank ℝ X3 = 3 := by
  simp [X3]

private lemma vol_ball_pos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : X3) 1) :=
  Metric.measure_ball_pos volume 0 zero_lt_one

private lemma vol_ball_lt_top : volume (Metric.ball (0 : X3) 1) < ⊤ :=
  measure_ball_lt_top

private lemma vol_ball_ne_zero : volume (Metric.ball (0 : X3) 1) ≠ 0 :=
  vol_ball_pos.ne'

private lemma vol_ball_ne_top : volume (Metric.ball (0 : X3) 1) ≠ ⊤ :=
  vol_ball_lt_top.ne

private lemma centered_ball_rpow_lintegral {α : ℝ} (hα0 : 0 < α) (hα3 : α < 3) :
    let B := Metric.ball (0 : X3) 1
    let v := (volume : Measure X3).restrict B
    let μ := (v Set.univ)⁻¹ • v
    ∫⁻ x : X3, ENNReal.ofReal (‖x‖ ^ (-α)) ∂μ = ENNReal.ofReal (3 / (3 - α)) := by
  intro B v μ
  have hv_univ : v Set.univ = volume B := by
    simp [v]
  have hB_ne0 : volume B ≠ 0 := vol_ball_ne_zero
  have hB_ne_top : volume B ≠ ⊤ := vol_ball_ne_top
  have hf_nn : 0 ≤ᵐ[μ] fun x : X3 => ‖x‖ ^ (-α) :=
    Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg x) _
  have hf_meas : Measurable (fun x : X3 => ‖x‖ ^ (-α)) :=
    continuous_norm.measurable.pow_const (-α)
  rw [MeasureTheory.lintegral_eq_lintegral_meas_lt μ hf_nn hf_meas.aemeasurable]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t 1 with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt.mpr ht1.2 ht2
  rw [hsplit, MeasureTheory.lintegral_union measurableSet_Ioi hdisj]
  have hpartA : (∫⁻ t : ℝ in Set.Ioc (0 : ℝ) 1, μ {x : X3 | t < ‖x‖ ^ (-α)}) = 1 := by
    have hconst : ∀ t ∈ Set.Ioc (0 : ℝ) 1, μ {x : X3 | t < ‖x‖ ^ (-α)} = 1 := by
      intro t ht
      have hset : {x : X3 | t < ‖x‖ ^ (-α)} ∩ B = B \ {0} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff, B,
          Metric.mem_ball, dist_zero_right]
        constructor
        · rintro ⟨hlt, hx1⟩
          refine ⟨hx1, ?_⟩
          intro hx0
          rw [hx0, norm_zero, Real.zero_rpow (by linarith)] at hlt
          linarith [ht.1]
        · rintro ⟨hx1, hx0⟩
          refine ⟨?_, hx1⟩
          have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have h1 : (1 : ℝ) < ‖x‖ ^ (-α) := by
            rw [Real.rpow_neg hnx.le]
            exact (one_lt_inv₀ (Real.rpow_pos_of_pos hnx α)).mpr (Real.rpow_lt_one hnx.le hx1 hα0)
          linarith [ht.2]
      have hmeas_zero : volume ({(0 : X3)} : Set X3) = 0 := by simp
      have hv_eq : v {x : X3 | t < ‖x‖ ^ (-α)} = volume B := by
        dsimp only [v]
        rw [Measure.restrict_apply (measurableSet_lt measurable_const hf_meas), hset,
          MeasureTheory.measure_diff (Set.singleton_subset_iff.mpr (Metric.mem_ball_self zero_lt_one))
            (measurableSet_singleton 0).nullMeasurableSet (by simp), hmeas_zero, tsub_zero]
      simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hv_univ, hv_eq]
      exact ENNReal.inv_mul_cancel hB_ne0 hB_ne_top
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc hconst,
      MeasureTheory.setLIntegral_const, Real.volume_Ioc]
    norm_num
  have hpartB : (∫⁻ t : ℝ in Set.Ioi (1 : ℝ), μ {x : X3 | t < ‖x‖ ^ (-α)}) =
      ENNReal.ofReal (α / (3 - α)) := by
    have hval : ∀ t ∈ Set.Ioi (1 : ℝ),
        μ {x : X3 | t < ‖x‖ ^ (-α)} = ENNReal.ofReal (t ^ (-(3 / α))) := by
      intro t ht
      have ht1 : (1 : ℝ) < t := ht
      have ht0 : 0 < t := by linarith
      set r : ℝ := t ^ (-(1 / α))
      have hr0 : 0 < r := Real.rpow_pos_of_pos ht0 _
      have hr1 : r < 1 := by
        dsimp only [r]
        rw [Real.rpow_neg ht0.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow ht1 (by positivity))
      have hset : {x : X3 | t < ‖x‖ ^ (-α)} ∩ B = Metric.ball (0 : X3) r \ {0} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff, B,
          Metric.mem_ball, dist_zero_right]
        constructor
        · rintro ⟨hlt, _⟩
          have hx0 : x ≠ 0 := by
            intro h0
            rw [h0, norm_zero, Real.zero_rpow (by linarith)] at hlt
            linarith
          refine ⟨?_, hx0⟩
          have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hpow := Real.rpow_lt_rpow ht0.le hlt (by positivity : 0 < 1 / α)
          rw [← Real.rpow_mul hnx.le] at hpow
          have hmul : -α * (1 / α) = -1 := by field_simp [hα0.ne']
          rw [hmul, Real.rpow_neg_one] at hpow
          have hinv := (inv_lt_inv₀ (inv_pos.mpr hnx) (Real.rpow_pos_of_pos ht0 (1 / α))).mpr hpow
          rw [inv_inv] at hinv
          simpa [r, Real.rpow_neg ht0.le] using hinv
        · rintro ⟨hxr, hx0⟩
          have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          refine ⟨?_, lt_trans hxr hr1⟩
          have hpow := Real.rpow_lt_rpow hnx.le hxr hα0
          have hrpow : r ^ α = t⁻¹ := by
            dsimp only [r]
            rw [← Real.rpow_mul ht0.le]
            have hmul : -(1 / α) * α = -1 := by field_simp [hα0.ne']
            rw [hmul, Real.rpow_neg_one]
          rw [hrpow] at hpow
          have hinv := (inv_lt_inv₀ (inv_pos.mpr ht0) (Real.rpow_pos_of_pos hnx α)).mpr hpow
          rw [inv_inv, ← Real.rpow_neg hnx.le] at hinv
          exact hinv
      have hmeas_zero : volume ({(0 : X3)} : Set X3) = 0 := by simp
      have hv_eq : v {x : X3 | t < ‖x‖ ^ (-α)} = ENNReal.ofReal (r ^ (3 : ℕ)) * volume B := by
        dsimp only [v]
        rw [Measure.restrict_apply (measurableSet_lt measurable_const hf_meas), hset,
          MeasureTheory.measure_diff (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr0))
            (measurableSet_singleton 0).nullMeasurableSet (by simp), hmeas_zero, tsub_zero]
        have hball := MeasureTheory.Measure.addHaar_ball (volume : Measure X3) (0 : X3) hr0.le
        rw [finrank_X3] at hball
        exact hball
      simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hv_univ, hv_eq]
      rw [mul_comm (ENNReal.ofReal (r ^ (3 : ℕ))) (volume B), ← mul_assoc,
        ENNReal.inv_mul_cancel hB_ne0 hB_ne_top, one_mul]
      congr 1
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1
      ring
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hval]
    have hexp : -(3 / α) < -1 := by
      have : 1 < 3 / α := (one_lt_div hα0).mpr hα3
      linarith
    have hint_rpow := integrableOn_Ioi_rpow_of_lt hexp zero_lt_one
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] fun t : ℝ => t ^ (-(3 / α)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_rpow hnn_ae]
    rw [integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
    congr 1
    have h3a : 3 - α ≠ 0 := by linarith
    have hm3a : -3 + α ≠ 0 := by linarith
    field_simp [hα0.ne', h3a, hm3a]
    ring
  rw [hpartA, hpartB, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  congr 1
  have h3a : 3 - α ≠ 0 := by linarith
  field_simp [h3a]
  ring

private lemma translated_ball_rpow_lintegral {α : ℝ} (hα0 : 0 < α) (hα3 : α < 3) (y : X3) :
    let B := Metric.ball (0 : X3) 1
    let v := (volume : Measure X3).restrict B
    let μ := (v Set.univ)⁻¹ • v
    ∫⁻ x : X3, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂μ ≤ ENNReal.ofReal (3 / (3 - α)) := by
  intro B v μ
  have hv_univ : v Set.univ = volume B := by simp [v]
  set By := Metric.ball y 1
  have hvol_eq : volume By = volume B := by
    have h1 := MeasureTheory.Measure.addHaar_ball (volume : Measure X3) y zero_le_one
    have h2 := MeasureTheory.Measure.addHaar_ball (volume : Measure X3) (0 : X3) zero_le_one
    exact h1.trans h2.symm
  have hB_lt_top : volume B < ⊤ := vol_ball_lt_top
  have hBy_lt_top : volume By < ⊤ := hvol_eq ▸ hB_lt_top
  -- Compare ∫_{B} ‖x - y‖^(-α) ≤ ∫_{By} ‖x - y‖^(-α)
  have hcomp : (∫⁻ x : X3 in B, ENNReal.ofReal (‖x - y‖ ^ (-α))) ≤
      ∫⁻ x : X3 in By, ENNReal.ofReal (‖x - y‖ ^ (-α)) := by
    have hB_split : B = (B ∩ By) ∪ (B \ By) := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_diff]; tauto
    have hBy_split : By = (B ∩ By) ∪ (By \ B) := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_diff]; tauto
    have hd1 : Disjoint (B ∩ By) (B \ By) := by
      rw [Set.disjoint_left]; intro x h1 h2; exact h2.2 h1.2
    have hd2 : Disjoint (B ∩ By) (By \ B) := by
      rw [Set.disjoint_left]; intro x h1 h2; exact h2.2 h1.1
    rw [hB_split, MeasureTheory.lintegral_union (measurableSet_ball.diff measurableSet_ball) hd1]
    conv_rhs => rw [hBy_split, MeasureTheory.lintegral_union (measurableSet_ball.diff measurableSet_ball) hd2]
    have hdiff_eq : volume (B \ By) = volume (By \ B) := by
      have h1 : volume B = volume (B ∩ By) + volume (B \ By) := by
        conv_lhs => rw [hB_split]
        exact MeasureTheory.measure_union hd1 (measurableSet_ball.diff measurableSet_ball)
      have h2 : volume By = volume (B ∩ By) + volume (By \ B) := by
        conv_lhs => rw [hBy_split]
        exact MeasureTheory.measure_union hd2 (measurableSet_ball.diff measurableSet_ball)
      have hinter_ne_top : volume (B ∩ By) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hB_lt_top).ne
      rw [hvol_eq] at h2
      exact (ENNReal.add_right_inj hinter_ne_top).mp (h1.symm.trans h2)
    have hle1 : (∫⁻ x : X3 in B \ By, ENNReal.ofReal (‖x - y‖ ^ (-α))) ≤ volume (B \ By) := by
      calc (∫⁻ x : X3 in B \ By, ENNReal.ofReal (‖x - y‖ ^ (-α)))
          ≤ ∫⁻ _x : X3 in B \ By, (1 : ℝ≥0∞) := by
            refine MeasureTheory.setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun x hx => ?_
            have hge1 : 1 ≤ ‖x - y‖ := by
              have hnot : x ∉ By := hx.2
              simp only [By, Metric.mem_ball, dist_eq_norm, not_lt] at hnot
              exact hnot
            have hle : ‖x - y‖ ^ (-α) ≤ 1 := by
              rw [Real.rpow_neg (by linarith)]
              exact inv_le_one_of_one_le₀ (Real.one_le_rpow hge1 hα0.le)
            exact (ENNReal.ofReal_le_ofReal hle).trans (by simp)
        _ = volume (B \ By) := by simp
    have hge1 : volume (By \ B) ≤ ∫⁻ x : X3 in By \ B, ENNReal.ofReal (‖x - y‖ ^ (-α)) := by
      calc volume (By \ B)
          = ∫⁻ _x : X3 in By \ B, (1 : ℝ≥0∞) := by simp
        _ ≤ ∫⁻ x : X3 in By \ B, ENNReal.ofReal (‖x - y‖ ^ (-α)) := by
            refine MeasureTheory.lintegral_mono_ae ?_
            have hne_y : ∀ᵐ x : X3 ∂(volume.restrict (By \ B)), x ≠ y := by
              have h0 : volume ({y} : Set X3) = 0 := by simp
              have h0r : (volume.restrict (By \ B)) ({y} : Set X3) = 0 := by
                rw [Measure.restrict_apply (measurableSet_singleton y)]
                exact measure_mono_null Set.inter_subset_left h0
              rw [ae_iff]
              simpa using h0r
            filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball), hne_y] with x hx hxy
            have hlt1 : ‖x - y‖ < 1 := by
              have hmem : x ∈ By := hx.1
              simp only [By, Metric.mem_ball, dist_eq_norm] at hmem
              exact hmem
            have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
            have hge : 1 ≤ ‖x - y‖ ^ (-α) := by
              rw [Real.rpow_neg hpos.le]
              exact (one_le_inv₀ (Real.rpow_pos_of_pos hpos α)).mpr (Real.rpow_le_one hpos.le hlt1.le hα0.le)
            exact (by simp : (1 : ℝ≥0∞) = ENNReal.ofReal 1).trans_le (ENNReal.ofReal_le_ofReal hge)
    exact add_le_add le_rfl (hle1.trans (hdiff_eq.trans_le hge1))
  -- Translate By back to B
  have htrans : (∫⁻ x : X3 in By, ENNReal.ofReal (‖x - y‖ ^ (-α))) =
      ∫⁻ z : X3 in B, ENNReal.ofReal (‖z‖ ^ (-α)) := by
    have hpre : By = (fun x : X3 => x - y) ⁻¹' B := by
      ext x; simp [By, B, Metric.mem_ball, dist_eq_norm]
    rw [hpre]
    have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure X3) y
    simpa using (hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight y)
      (fun z : X3 => ENNReal.ofReal (‖z‖ ^ (-α))) B)
  have hcent := centered_ball_rpow_lintegral hα0 hα3
  dsimp only [μ, v] at hcent ⊢
  rw [MeasureTheory.lintegral_smul_measure, smul_eq_mul, Measure.restrict_apply_univ] at hcent ⊢
  rw [← hcent]
  exact mul_le_mul_of_nonneg_left (hcomp.trans_eq htrans) zero_le

end StripUnitBallPenaltyAux

theorem Conjectures.Tfc.StripUnitBallPenalty : (by
    classical
    exact
    ∀ (q : ℝ), 9 < q → q < (9983:ℝ)/1000 →
    let X := EuclideanSpace ℝ (Fin 3);
    let B := Metric.ball (0:X) 1;
    let v := (MeasureTheory.volume : MeasureTheory.Measure X).restrict B;
    let μ := (v Set.univ)⁻¹ • v;
    let J := (2*q/(q-6)) ^ (2/(q-2));
    let t := 7*q/(2*(q-9));
    let s := q/(2*(q-6));
    let c := 2*J^4 * (((3-2*s)*J/3) ^ (1/s)) / (t ^ (12/q));
    ∀ U : X → ℝ, Measurable U → (∀ x ∈ B, J ≤ U x) →
    let m := ∫ x, U x ∂μ;
    MeasureTheory.Integrable U μ →
    MeasureTheory.Integrable (fun x => U x ^ (q/2)) μ →
    (∫ x, U x ^ (q/2) ∂μ) = t*m →
    let G := fun z : X × X => ((U z.1)^3 * (U z.2)^3) / ‖z.1 - z.2‖^2;
    let d := ∫ z, G z ∂(μ.prod μ);
    MeasureTheory.Integrable G (μ.prod μ) ∧ 0 < d ∧ c ≤ 2*J^4*m^2/d) := by
  classical
  dsimp only
  intro q hq9 hqup
  set X := EuclideanSpace ℝ (Fin 3)
  set B := Metric.ball (0 : X) 1
  set v := (MeasureTheory.volume : MeasureTheory.Measure X).restrict B
  set μ := (v Set.univ)⁻¹ • v
  set J := (2 * q / (q - 6)) ^ (2 / (q - 2))
  set t := 7 * q / (2 * (q - 9))
  set s := q / (2 * (q - 6))
  set c := 2 * J ^ 4 * (((3 - 2 * s) * J / 3) ^ (1 / s)) / (t ^ (12 / q))
  intro U hU_meas hU_ge
  set m := ∫ x, U x ∂μ
  intro hU_int hUq_int hUq_eq
  set G : X × X → ℝ := fun z => ((U z.1) ^ 3 * (U z.2) ^ 3) / ‖z.1 - z.2‖ ^ 2
  set d := ∫ z, G z ∂(μ.prod μ)
  -- Basic positivity facts
  have hv_univ : v Set.univ = volume B := by simp [v]
  have hB_ne0 : volume B ≠ 0 := StripUnitBallPenaltyAux.vol_ball_ne_zero
  have hB_ne_top : volume B ≠ ⊤ := StripUnitBallPenaltyAux.vol_ball_ne_top
  haveI hμ_prob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hv_univ]
    exact ENNReal.inv_mul_cancel hB_ne0 hB_ne_top
  have hq0 : 0 < q := by linarith
  have hq6 : 0 < q - 6 := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hq9_pos : 0 < q - 9 := by linarith
  have hq12 : 0 < 12 - q := by linarith
  have hJ_pos : 0 < J := Real.rpow_pos_of_pos (by positivity) _
  have ht_pos : 0 < t := by positivity
  have hs_pos : 0 < s := by positivity
  have hs_gt1 : 1 < s := by
    dsimp only [s]
    rw [one_lt_div (by positivity)]
    linarith
  have h2s_lt3 : 2 * s < 3 := by
    dsimp only [s]
    have : 2 * (q / (2 * (q - 6))) = q / (q - 6) := by field_simp [hq6.ne']
    rw [this, div_lt_iff₀ hq6]
    linarith
  have h3_2s_pos : 0 < 3 - 2 * s := by linarith
  -- μ is supported on B
  have hμ_B : ∀ᵐ x ∂μ, x ∈ B := by
    rw [ae_iff]
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, v]
    have hcomp : {x : X | ¬ x ∈ B} = Bᶜ := rfl
    rw [hcomp, Measure.restrict_apply measurableSet_ball.compl]
    have : Bᶜ ∩ B = ∅ := by ext x; simp
    rw [this, measure_empty, mul_zero]
  have hU_ge_ae : ∀ᵐ x ∂μ, J ≤ U x := hμ_B.mono fun x hx => hU_ge x hx
  have hU_nn_ae : ∀ᵐ x ∂μ, 0 ≤ U x := hU_ge_ae.mono fun _ hx => le_trans hJ_pos.le hx
  have hm_ge_J : J ≤ m := by
    have h1 : (∫ _x : X, J ∂μ) ≤ ∫ x : X, U x ∂μ :=
      MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const J) hU_int hU_ge_ae
    simpa [m] using h1
  have hm_pos : 0 < m := lt_of_lt_of_le hJ_pos hm_ge_J
  have htm_pos : 0 < t * m := mul_pos ht_pos hm_pos
  -- lintegral of U^(q/2) equals ofReal (t * m)
  have hUq_nn_ae : 0 ≤ᵐ[μ] fun x : X => U x ^ (q / 2) :=
    hU_nn_ae.mono fun _ hx => Real.rpow_nonneg hx _
  have hlint_Uq : (∫⁻ x : X, ENNReal.ofReal (U x ^ (q / 2)) ∂μ) = ENNReal.ofReal (t * m) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hUq_int hUq_nn_ae, hUq_eq]
  -- Row integral bound for ‖x - y‖^(-2s)
  have hrow : ∀ y : X, (∫⁻ x : X, ENNReal.ofReal (‖x - y‖ ^ (-(2 * s))) ∂μ) ≤
      ENNReal.ofReal (3 / (3 - 2 * s)) :=
    fun y => StripUnitBallPenaltyAux.translated_ball_rpow_lintegral (by positivity) h2s_lt3 y
  -- 3-factor Hölder on P = μ.prod μ
  set P := μ.prod μ
  set r0 : ℝ := q / (12 - q)
  have hr0_gt1 : 1 < r0 := by
    dsimp only [r0]; rw [one_lt_div hq12]; linarith
  have hconj_r0s : r0.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr0_gt1, ?_⟩
    dsimp only [r0, s]
    field_simp [hq0.ne', hq12.ne', hq6.ne']
    ring
  set f0 : X × X → ℝ≥0∞ := fun z =>
    (ENNReal.ofReal (U z.1 ^ (q / 2)) * ENNReal.ofReal (U z.2 ^ (q / 2))) ^ (1 / r0)
  set h1 : X × X → ℝ≥0∞ := fun z =>
    (ENNReal.ofReal (U z.1 ^ (q / 2)) * ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(2 * s)))) ^ (1 / (2 * s))
  set h2 : X × X → ℝ≥0∞ := fun z =>
    (ENNReal.ofReal (U z.2 ^ (q / 2)) * ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(2 * s)))) ^ (1 / (2 * s))
  set g : X × X → ℝ≥0∞ := fun z => h1 z * h2 z
  -- Measurability of U, G, f0, h1, h2, g
  have hU1_meas : Measurable (fun z : X × X => U z.1) := hU_meas.comp measurable_fst
  have hU2_meas : Measurable (fun z : X × X => U z.2) := hU_meas.comp measurable_snd
  have hdist_meas : Measurable (fun z : X × X => ‖z.1 - z.2‖) :=
    continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)
  have hG_meas : Measurable G :=
    ((hU1_meas.pow_const 3).mul (hU2_meas.pow_const 3)).div (hdist_meas.pow_const 2)
  have hf0_meas : Measurable f0 :=
    ((ENNReal.measurable_ofReal.comp (hU1_meas.pow_const (q / 2))).mul
      (ENNReal.measurable_ofReal.comp (hU2_meas.pow_const (q / 2)))).pow_const (1 / r0)
  have hh1_meas : Measurable h1 :=
    ((ENNReal.measurable_ofReal.comp (hU1_meas.pow_const (q / 2))).mul
      (ENNReal.measurable_ofReal.comp (hdist_meas.pow_const (-(2 * s))))).pow_const (1 / (2 * s))
  have hh2_meas : Measurable h2 :=
    ((ENNReal.measurable_ofReal.comp (hU2_meas.pow_const (q / 2))).mul
      (ENNReal.measurable_ofReal.comp (hdist_meas.pow_const (-(2 * s))))).pow_const (1 / (2 * s))
  have hg_meas : Measurable g := hh1_meas.mul hh2_meas
  -- Diagonal has P-measure 0
  have hdiag_zero : P {z : X × X | z.1 = z.2} = 0 := by
    have hmeas_diag : MeasurableSet {z : X × X | z.1 = z.2} := isClosed_diagonal.measurableSet
    dsimp only [P]
    rw [Measure.prod_apply hmeas_diag]
    have hsec : ∀ x : X, μ (Prod.mk x ⁻¹' {z : X × X | z.1 = z.2}) = 0 := by
      intro x
      have hset : Prod.mk x ⁻¹' {z : X × X | z.1 = z.2} = {x} := by ext y; simp [eq_comm]
      rw [hset]
      simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, v]
      rw [Measure.restrict_apply (measurableSet_singleton x)]
      have h0 : volume ({x} : Set X) = 0 := by simp
      rw [measure_mono_null Set.inter_subset_left h0, mul_zero]
    rw [lintegral_congr hsec]
    simp
  have hne_ae : ∀ᵐ z : X × X ∂P, z.1 ≠ z.2 := by
    rw [ae_iff]; simpa using hdiag_zero
  have hBB_ae : ∀ᵐ z : X × X ∂P, z.1 ∈ B ∧ z.2 ∈ B := by
    have h1 := Measure.ae_prod_iff_ae_ae (μ := μ) (ν := μ)
      (p := fun z : X × X => z.1 ∈ B ∧ z.2 ∈ B) (measurableSet_ball.prod measurableSet_ball)
    rw [h1]
    filter_upwards [hμ_B] with x hx
    filter_upwards [hμ_B] with y hy
    exact ⟨hx, hy⟩
  -- Pointwise identity ENNReal.ofReal (G z) = f0 z * g z for a.e. z
  have hG_eq_ae : ∀ᵐ z : X × X ∂P, ENNReal.ofReal (G z) = f0 z * g z := by
    filter_upwards [hBB_ae, hne_ae] with z ⟨hz1, hz2⟩ hne
    have hu1 : 0 < U z.1 := lt_of_lt_of_le hJ_pos (hU_ge z.1 hz1)
    have hu2 : 0 < U z.2 := lt_of_lt_of_le hJ_pos (hU_ge z.2 hz2)
    have hnd : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    dsimp only [G, f0, g, h1, h2]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu1.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hu1.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hu2.le _),
      ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hu1 _) (Real.rpow_pos_of_pos hu2 _)),
      ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hu1 _) (Real.rpow_pos_of_pos hnd _)),
      ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hu2 _) (Real.rpow_pos_of_pos hnd _)),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (Real.rpow_nonneg hu1.le _) (Real.rpow_nonneg hu2.le _),
      Real.mul_rpow (Real.rpow_nonneg hu1.le _) (Real.rpow_nonneg hnd.le _),
      Real.mul_rpow (Real.rpow_nonneg hu2.le _) (Real.rpow_nonneg hnd.le _),
      ← Real.rpow_mul hu1.le, ← Real.rpow_mul hu2.le,
      ← Real.rpow_mul hu1.le, ← Real.rpow_mul hnd.le,
      ← Real.rpow_mul hu2.le]
    have he1 : q / 2 * (1 / r0) + q / 2 * (1 / (2 * s)) = 3 := by
      dsimp only [r0, s]; field_simp [hq0.ne', hq12.ne', hq6.ne']; ring
    have he2 : -(2 * s) * (1 / (2 * s)) + -(2 * s) * (1 / (2 * s)) = -2 := by
      field_simp [hs_pos.ne']; ring
    calc ((U z.1) ^ 3 * (U z.2) ^ 3) / ‖z.1 - z.2‖ ^ 2
        = (U z.1) ^ (3 : ℝ) * (U z.2) ^ (3 : ℝ) * ‖z.1 - z.2‖ ^ (-2 : ℝ) := by
          rw [div_eq_mul_inv, Real.rpow_neg hnd.le,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = (U z.1 ^ (q / 2 * (1 / r0)) * U z.1 ^ (q / 2 * (1 / (2 * s)))) *
            (U z.2 ^ (q / 2 * (1 / r0)) * U z.2 ^ (q / 2 * (1 / (2 * s)))) *
            (‖z.1 - z.2‖ ^ (-(2 * s) * (1 / (2 * s))) * ‖z.1 - z.2‖ ^ (-(2 * s) * (1 / (2 * s)))) := by
          rw [← Real.rpow_add hu1, ← Real.rpow_add hu2, ← Real.rpow_add hnd, he1, he2]
      _ = U z.1 ^ (q / 2 * (1 / r0)) * U z.2 ^ (q / 2 * (1 / r0)) *
            (U z.1 ^ (q / 2 * (1 / (2 * s))) * ‖z.1 - z.2‖ ^ (-(2 * s) * (1 / (2 * s))) *
              (U z.2 ^ (q / 2 * (1 / (2 * s))) * ‖z.1 - z.2‖ ^ (-(2 * s) * (1 / (2 * s))))) := by
          ring
  -- Bound ∫⁻ f0^r0 ∂P = ofReal ((t * m)^2)
  have hlint_f0 : (∫⁻ z : X × X, f0 z ^ r0 ∂P) = ENNReal.ofReal ((t * m) ^ 2) := by
    have hrew : (fun z : X × X => f0 z ^ r0) =
        fun z : X × X => ENNReal.ofReal (U z.1 ^ (q / 2)) * ENNReal.ofReal (U z.2 ^ (q / 2)) := by
      funext z
      dsimp only [f0]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : r0 ≠ 0), ENNReal.rpow_one]
    dsimp only [P]
    have hmuq : Measurable (fun x : X => ENNReal.ofReal (U x ^ (q / 2))) :=
      ENNReal.measurable_ofReal.comp (hU_meas.pow_const (q / 2))
    rw [hrew, MeasureTheory.lintegral_prod_mul hmuq.aemeasurable hmuq.aemeasurable,
      hlint_Uq, ← ENNReal.ofReal_mul htm_pos.le, sq]
  -- Bound ∫⁻ h1^(2s) ∂P and ∫⁻ h2^(2s) ∂P
  have hlint_h1 : (∫⁻ z : X × X, h1 z ^ (2 * s) ∂P) ≤
      ENNReal.ofReal (3 / (3 - 2 * s) * (t * m)) := by
    have hrew : (fun z : X × X => h1 z ^ (2 * s)) =
        fun z : X × X => ENNReal.ofReal (U z.1 ^ (q / 2)) * ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(2 * s))) := by
      funext z
      dsimp only [h1]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : 2 * s ≠ 0), ENNReal.rpow_one]
    dsimp only [P]
    have hm1 : Measurable (fun z : X × X => ENNReal.ofReal (U z.1 ^ (q / 2)) * ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(2 * s)))) :=
      (ENNReal.measurable_ofReal.comp (hU1_meas.pow_const (q / 2))).mul
        (ENNReal.measurable_ofReal.comp (hdist_meas.pow_const (-(2 * s))))
    rw [hrew, MeasureTheory.lintegral_prod _ hm1.aemeasurable]
    have hinner : ∀ x : X,
        (∫⁻ y : X, ENNReal.ofReal (U x ^ (q / 2)) * ENNReal.ofReal (‖x - y‖ ^ (-(2 * s))) ∂μ) ≤
        ENNReal.ofReal (U x ^ (q / 2)) * ENNReal.ofReal (3 / (3 - 2 * s)) := by
      intro x
      have hmx : Measurable (fun y : X => ENNReal.ofReal (‖x - y‖ ^ (-(2 * s)))) :=
        ENNReal.measurable_ofReal.comp
          ((continuous_norm.measurable.comp (measurable_const.sub measurable_id)).pow_const (-(2 * s)))
      rw [MeasureTheory.lintegral_const_mul _ hmx]
      have hsym : (fun y : X => ENNReal.ofReal (‖x - y‖ ^ (-(2 * s)))) =
          fun y : X => ENNReal.ofReal (‖y - x‖ ^ (-(2 * s))) := by
        funext y; rw [norm_sub_rev]
      rw [hsym]
      exact mul_le_mul_of_nonneg_left (hrow x) zero_le
    have hmuq : Measurable (fun x : X => ENNReal.ofReal (U x ^ (q / 2))) :=
      ENNReal.measurable_ofReal.comp (hU_meas.pow_const (q / 2))
    calc (∫⁻ x : X, ∫⁻ y : X, ENNReal.ofReal (U x ^ (q / 2)) * ENNReal.ofReal (‖x - y‖ ^ (-(2 * s))) ∂μ ∂μ)
        ≤ ∫⁻ x : X, ENNReal.ofReal (U x ^ (q / 2)) * ENNReal.ofReal (3 / (3 - 2 * s)) ∂μ :=
          MeasureTheory.lintegral_mono hinner
      _ = (∫⁻ x : X, ENNReal.ofReal (U x ^ (q / 2)) ∂μ) * ENNReal.ofReal (3 / (3 - 2 * s)) :=
          MeasureTheory.lintegral_mul_const _ hmuq
      _ = ENNReal.ofReal (3 / (3 - 2 * s) * (t * m)) := by
          rw [hlint_Uq, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  have hlint_h2 : (∫⁻ z : X × X, h2 z ^ (2 * s) ∂P) ≤
      ENNReal.ofReal (3 / (3 - 2 * s) * (t * m)) := by
    have hrew : (fun z : X × X => h2 z ^ (2 * s)) =
        fun z : X × X => ENNReal.ofReal (U z.2 ^ (q / 2)) * ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(2 * s))) := by
      funext z
      dsimp only [h2]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : 2 * s ≠ 0), ENNReal.rpow_one]
    dsimp only [P]
    have hm2 : Measurable (fun z : X × X => ENNReal.ofReal (U z.2 ^ (q / 2)) * ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(2 * s)))) :=
      (ENNReal.measurable_ofReal.comp (hU2_meas.pow_const (q / 2))).mul
        (ENNReal.measurable_ofReal.comp (hdist_meas.pow_const (-(2 * s))))
    rw [hrew, MeasureTheory.lintegral_prod_symm _ hm2.aemeasurable]
    have hinner : ∀ y : X,
        (∫⁻ x : X, ENNReal.ofReal (U y ^ (q / 2)) * ENNReal.ofReal (‖x - y‖ ^ (-(2 * s))) ∂μ) ≤
        ENNReal.ofReal (U y ^ (q / 2)) * ENNReal.ofReal (3 / (3 - 2 * s)) := by
      intro y
      have hmy : Measurable (fun x : X => ENNReal.ofReal (‖x - y‖ ^ (-(2 * s)))) :=
        ENNReal.measurable_ofReal.comp
          ((continuous_norm.measurable.comp (measurable_id.sub measurable_const)).pow_const (-(2 * s)))
      rw [MeasureTheory.lintegral_const_mul _ hmy]
      exact mul_le_mul_of_nonneg_left (hrow y) zero_le
    have hmuq : Measurable (fun y : X => ENNReal.ofReal (U y ^ (q / 2))) :=
      ENNReal.measurable_ofReal.comp (hU_meas.pow_const (q / 2))
    calc (∫⁻ y : X, ∫⁻ x : X, ENNReal.ofReal (U y ^ (q / 2)) * ENNReal.ofReal (‖x - y‖ ^ (-(2 * s))) ∂μ ∂μ)
        ≤ ∫⁻ y : X, ENNReal.ofReal (U y ^ (q / 2)) * ENNReal.ofReal (3 / (3 - 2 * s)) ∂μ :=
          MeasureTheory.lintegral_mono hinner
      _ = (∫⁻ y : X, ENNReal.ofReal (U y ^ (q / 2)) ∂μ) * ENNReal.ofReal (3 / (3 - 2 * s)) :=
          MeasureTheory.lintegral_mul_const _ hmuq
      _ = ENNReal.ofReal (3 / (3 - 2 * s) * (t * m)) := by
          rw [hlint_Uq, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  -- Bound ∫⁻ g^s ∂P via Cauchy-Schwarz (2, 2)
  have hlint_gs : (∫⁻ z : X × X, g z ^ s ∂P) ≤ ENNReal.ofReal (3 / (3 - 2 * s) * (t * m)) := by
    have hrew : (fun z : X × X => g z ^ s) = (fun z => h1 z ^ s) * (fun z => h2 z ^ s) := by
      funext z; dsimp only [g, Pi.mul_apply]; exact ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le
    rw [hrew]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
      (hh1_meas.pow_const s).aemeasurable (hh2_meas.pow_const s).aemeasurable
    have h1sq : (∫⁻ z : X × X, (h1 z ^ s) ^ (2 : ℝ) ∂P) ≤ ENNReal.ofReal (3 / (3 - 2 * s) * (t * m)) := by
      have : (fun z : X × X => (h1 z ^ s) ^ (2 : ℝ)) = fun z => h1 z ^ (2 * s) := by
        funext z; rw [← ENNReal.rpow_mul, mul_comm]
      rw [this]; exact hlint_h1
    have h2sq : (∫⁻ z : X × X, (h2 z ^ s) ^ (2 : ℝ) ∂P) ≤ ENNReal.ofReal (3 / (3 - 2 * s) * (t * m)) := by
      have : (fun z : X × X => (h2 z ^ s) ^ (2 : ℝ)) = fun z => h2 z ^ (2 * s) := by
        funext z; rw [← ENNReal.rpow_mul, mul_comm]
      rw [this]; exact hlint_h2
    calc (∫⁻ z : X × X, ((fun z => h1 z ^ s) * (fun z => h2 z ^ s)) z ∂P)
        ≤ (∫⁻ z : X × X, (h1 z ^ s) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) *
            (∫⁻ z : X × X, (h2 z ^ s) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := hcs
      _ ≤ (ENNReal.ofReal (3 / (3 - 2 * s) * (t * m))) ^ (1 / (2 : ℝ)) *
            (ENNReal.ofReal (3 / (3 - 2 * s) * (t * m))) ^ (1 / (2 : ℝ)) :=
          mul_le_mul' (ENNReal.rpow_le_rpow h1sq (by norm_num))
            (ENNReal.rpow_le_rpow h2sq (by norm_num))
      _ = ENNReal.ofReal (3 / (3 - 2 * s) * (t * m)) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          norm_num
  -- Apply Hölder (r0, s) to ∫⁻ ofReal (G z) ∂P
  have hlint_G : (∫⁻ z : X × X, ENNReal.ofReal (G z) ∂P) ≤
      ENNReal.ofReal ((3 / (3 - 2 * s)) ^ (1 / s) * (t * m) ^ (12 / q)) := by
    rw [MeasureTheory.lintegral_congr_ae hG_eq_ae]
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj_r0s hf0_meas.aemeasurable hg_meas.aemeasurable
    have hstep : (∫⁻ z : X × X, f0 z * g z ∂P) ≤
        (ENNReal.ofReal ((t * m) ^ 2)) ^ (1 / r0) *
          (ENNReal.ofReal (3 / (3 - 2 * s) * (t * m))) ^ (1 / s) := by
      calc (∫⁻ z : X × X, f0 z * g z ∂P)
          ≤ (∫⁻ z : X × X, f0 z ^ r0 ∂P) ^ (1 / r0) * (∫⁻ z : X × X, g z ^ s ∂P) ^ (1 / s) := hhol
        _ ≤ (ENNReal.ofReal ((t * m) ^ 2)) ^ (1 / r0) *
              (ENNReal.ofReal (3 / (3 - 2 * s) * (t * m))) ^ (1 / s) := by
            rw [hlint_f0]
            exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hlint_gs (by positivity)) zero_le
    refine hstep.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos htm_pos),
      ENNReal.ofReal_rpow_of_pos (mul_pos (by positivity) htm_pos),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) htm_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul htm_pos.le]
    have hexp : (2 : ℝ) * (1 / r0) + 1 / s = 12 / q := by
      dsimp only [r0, s]; field_simp [hq0.ne', hq12.ne', hq6.ne']; ring
    calc (t * m) ^ ((2 : ℕ) * (1 / r0)) * ((3 / (3 - 2 * s)) ^ (1 / s) * (t * m) ^ (1 / s))
        = (3 / (3 - 2 * s)) ^ (1 / s) * ((t * m) ^ ((2 : ℝ) * (1 / r0)) * (t * m) ^ (1 / s)) := by
          norm_num; ring
      _ = (3 / (3 - 2 * s)) ^ (1 / s) * (t * m) ^ (12 / q) := by
          rw [← Real.rpow_add htm_pos, hexp]
  -- Deduce Integrable G P, d ≤ bound, and 0 < d
  have hG_nn_ae : 0 ≤ᵐ[P] G := by
    filter_upwards [hBB_ae] with z ⟨hz1, hz2⟩
    have hu1 : 0 ≤ U z.1 := le_trans hJ_pos.le (hU_ge z.1 hz1)
    have hu2 : 0 ≤ U z.2 := le_trans hJ_pos.le (hU_ge z.2 hz2)
    dsimp only [G]; positivity
  have hG_int : MeasureTheory.Integrable G P := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal hG_nn_ae]
    exact lt_of_le_of_lt hlint_G ENNReal.ofReal_lt_top
  have hd_le : d ≤ (3 / (3 - 2 * s)) ^ (1 / s) * (t * m) ^ (12 / q) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_G
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hG_int hG_nn_ae,
      ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg_of_ae hG_nn_ae),
      ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hd_pos : 0 < d := by
    have hlow : ∀ᵐ z : X × X ∂P, J ^ 6 / 4 ≤ G z := by
      filter_upwards [hBB_ae, hne_ae] with z ⟨hz1, hz2⟩ hne
      have hu1 : J ≤ U z.1 := hU_ge z.1 hz1
      have hu2 : J ≤ U z.2 := hU_ge z.2 hz2
      have hnd_pos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hnd_lt2 : ‖z.1 - z.2‖ ≤ 2 := by
        have h1 : ‖z.1‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hz1
        have h2 : ‖z.2‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hz2
        calc ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith
      have hnd2 : ‖z.1 - z.2‖ ^ 2 ≤ 4 := by nlinarith
      have hnum : J ^ 6 ≤ (U z.1) ^ 3 * (U z.2) ^ 3 := by
        have hu1_nn : 0 ≤ U z.1 := le_trans hJ_pos.le hu1
        have hu2_nn : 0 ≤ U z.2 := le_trans hJ_pos.le hu2
        have h1 : J ^ 3 ≤ (U z.1) ^ 3 := pow_le_pow_left₀ hJ_pos.le hu1 3
        have h2 : J ^ 3 ≤ (U z.2) ^ 3 := pow_le_pow_left₀ hJ_pos.le hu2 3
        have h3 : J ^ 3 * J ^ 3 ≤ (U z.1) ^ 3 * (U z.2) ^ 3 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith [show J ^ 6 = J ^ 3 * J ^ 3 by ring]
      dsimp only [G]
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hnd_pos)]
      nlinarith [hnum, hnd2, pow_nonneg hJ_pos.le 6, sq_nonneg ‖z.1 - z.2‖]
    have hI := MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const (J ^ 6 / 4)) hG_int hlow
    have hconst : (∫ _z : X × X, J ^ 6 / 4 ∂P) = J ^ 6 / 4 := by simp
    rw [hconst] at hI
    exact lt_of_lt_of_le (by positivity) hI
  -- Final inequality: c ≤ 2 * J^4 * m^2 / d
  have hc_le : c ≤ 2 * J ^ 4 * m ^ 2 / d := by
    have hdenom_pos : 0 < (3 / (3 - 2 * s)) ^ (1 / s) * (t * m) ^ (12 / q) := by positivity
    have hstep1 : 2 * J ^ 4 * m ^ 2 / ((3 / (3 - 2 * s)) ^ (1 / s) * (t * m) ^ (12 / q)) ≤
        2 * J ^ 4 * m ^ 2 / d :=
      div_le_div_of_nonneg_left (by positivity) hd_pos hd_le
    refine le_trans ?_ hstep1
    have hexp_m : (2 : ℝ) - 12 / q = 1 / s := by
      dsimp only [s]; field_simp [hq0.ne', hq6.ne']; ring
    have hinv_rpow : ((3 / (3 - 2 * s)) ^ (1 / s))⁻¹ = ((3 - 2 * s) / 3) ^ (1 / s) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have hm_pow : J ^ (1 / s) ≤ m ^ (1 / s) :=
      Real.rpow_le_rpow hJ_pos.le hm_ge_J (by positivity)
    have hrew_rhs :
        2 * J ^ 4 * m ^ 2 / ((3 / (3 - 2 * s)) ^ (1 / s) * (t * m) ^ (12 / q)) =
        2 * J ^ 4 * (((3 - 2 * s) / 3) ^ (1 / s) * m ^ (1 / s)) / (t ^ (12 / q)) := by
      rw [Real.mul_rpow ht_pos.le hm_pos.le]
      have hm2 : m ^ 2 / m ^ (12 / q) = m ^ (1 / s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hm_pos, show ((2 : ℕ) : ℝ) - 12 / q = 1 / s by
          norm_num; simpa [one_div] using hexp_m]
      calc 2 * J ^ 4 * m ^ 2 / ((3 / (3 - 2 * s)) ^ (1 / s) * (t ^ (12 / q) * m ^ (12 / q)))
          = 2 * J ^ 4 * (((3 / (3 - 2 * s)) ^ (1 / s))⁻¹ * (m ^ 2 / m ^ (12 / q))) / (t ^ (12 / q)) := by
            field_simp [ht_pos.ne', (Real.rpow_pos_of_pos hm_pos (12 / q)).ne',
              (Real.rpow_pos_of_pos (by positivity : 0 < 3 / (3 - 2 * s)) (1 / s)).ne',
              (Real.rpow_pos_of_pos ht_pos (12 / q)).ne']
        _ = 2 * J ^ 4 * (((3 - 2 * s) / 3) ^ (1 / s) * m ^ (1 / s)) / (t ^ (12 / q)) := by
            rw [hinv_rpow, hm2]
    rw [hrew_rhs]
    dsimp only [c]
    have hsplit : ((3 - 2 * s) * J / 3) ^ (1 / s) = ((3 - 2 * s) / 3) ^ (1 / s) * J ^ (1 / s) := by
      rw [show (3 - 2 * s) * J / 3 = ((3 - 2 * s) / 3) * J by ring,
        Real.mul_rpow (by positivity) hJ_pos.le]
    rw [hsplit]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_pow (by positivity)) (by positivity))
      (by positivity)
  exact ⟨hG_int, hd_pos, hc_le⟩
