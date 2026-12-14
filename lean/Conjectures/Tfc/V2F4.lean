import Mathlib

theorem Conjectures.Tfc.V2F4 : (by
    classical
    exact
      ∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X) (v y : X → ℝ),
        (∀ᵐ x ∂μ, 0 ≤ v x ∧ 0 ≤ y x) → MeasureTheory.AEStronglyMeasurable v μ →
        MeasureTheory.AEStronglyMeasurable y μ → MeasureTheory.Integrable v μ → (∫ x, v x ∂μ) = 1/2 →
        MeasureTheory.Integrable (fun x => v x * (y x)^4) μ →
        let a := ∫ x, v x * (y x)^4 ∂μ
        let J := fun (P : X → ℝ) => ∫ x, 5 * v x * (y x)^3 * P x ∂μ
        a ≤ (277719101830822407068413473217364339758390514616179200088:ℝ)/2^192 →
        (∀ P : X → ℝ, MeasureTheory.AEStronglyMeasurable P μ → MeasureTheory.Integrable (fun x => v x*(P x)^4) μ →
          (max (J P) 0)^4 ≤ 625 * a^3 * (∫ x, v x * (max (P x) 0)^4 ∂μ) ∧
          (max (-(J P)) 0)^4 ≤ 625 * a^3 * (∫ x, v x * (max (-(P x)) 0)^4 ∂μ)) ∧
        J (fun _ => 1) < 41/100) := by
  intro X _ μ v y hvy hv_meas hy_meas hv_int hv_half hvy4 a J ha_ub
  have young4 : ∀ u t : ℝ, 4 * u ^ 3 * t ≤ 3 * u ^ 4 + t ^ 4 := fun u t => by
    nlinarith [sq_nonneg (u - t), sq_nonneg (u + t), sq_nonneg u]
  have ha_nonneg : 0 ≤ a := by
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [hvy] with x ⟨hv, hy⟩
    positivity
  have hmain : ∀ P : X → ℝ, MeasureTheory.AEStronglyMeasurable P μ →
      MeasureTheory.Integrable (fun x => v x * (P x) ^ 4) μ →
      (max (J P) 0) ^ 4 ≤ 625 * a ^ 3 * (∫ x, v x * (max (P x) 0) ^ 4 ∂μ) := by
    intro P hP_meas hP4_int
    let Pp : X → ℝ := fun x => max (P x) 0
    have hPp_meas : MeasureTheory.AEStronglyMeasurable Pp μ :=
      hP_meas.sup MeasureTheory.aestronglyMeasurable_const
    have hPp4_int : MeasureTheory.Integrable (fun x => v x * (Pp x) ^ 4) μ := by
      refine MeasureTheory.Integrable.mono' hP4_int (hv_meas.mul (hPp_meas.pow 4)) ?_
      filter_upwards [hvy] with x ⟨hv, _⟩
      rw [Real.norm_of_nonneg (by positivity)]
      have hle : (Pp x) ^ 4 ≤ (P x) ^ 4 := by
        dsimp [Pp]
        by_cases h : 0 ≤ P x
        · rw [max_eq_left h]
        · rw [max_eq_right (le_of_not_ge h), zero_pow (by norm_num)]
          positivity
      exact mul_le_mul_of_nonneg_left hle hv
    have hdom_int : MeasureTheory.Integrable (fun x => v x * (y x) ^ 4 + v x * (P x) ^ 4) μ :=
      hvy4.add hP4_int
    have hJP_int : MeasureTheory.Integrable (fun x => v x * (y x) ^ 3 * P x) μ := by
      refine MeasureTheory.Integrable.mono' hdom_int
        ((hv_meas.mul (hy_meas.pow 3)).mul hP_meas) ?_
      filter_upwards [hvy] with x ⟨hv, hy⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg (pow_nonneg hy 3)]
      have hy4 := young4 (y x) |P x|
      have h1 : (y x) ^ 3 * |P x| ≤ (y x) ^ 4 + (P x) ^ 4 := by
        have hp : |P x| ^ 4 = (P x) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
        rw [hp] at hy4
        nlinarith [pow_nonneg hy 4, pow_nonneg (sq_nonneg (P x)) 2]
      calc v x * (y x) ^ 3 * |P x| = v x * ((y x) ^ 3 * |P x|) := by ring
        _ ≤ v x * ((y x) ^ 4 + (P x) ^ 4) := mul_le_mul_of_nonneg_left h1 hv
        _ = v x * (y x) ^ 4 + v x * (P x) ^ 4 := by ring
    have hJPp_int : MeasureTheory.Integrable (fun x => v x * (y x) ^ 3 * Pp x) μ := by
      refine MeasureTheory.Integrable.mono' hdom_int
        ((hv_meas.mul (hy_meas.pow 3)).mul hPp_meas) ?_
      filter_upwards [hvy] with x ⟨hv, hy⟩
      have hPp_nn : 0 ≤ Pp x := le_max_right _ _
      rw [Real.norm_of_nonneg (by positivity)]
      have hPp4_le : (Pp x) ^ 4 ≤ (P x) ^ 4 := by
        dsimp [Pp]
        by_cases h : 0 ≤ P x
        · rw [max_eq_left h]
        · rw [max_eq_right (le_of_not_ge h), zero_pow (by norm_num)]
          positivity
      have hy4 := young4 (y x) (Pp x)
      have h1 : (y x) ^ 3 * Pp x ≤ (y x) ^ 4 + (P x) ^ 4 := by
        nlinarith [pow_nonneg hy 4, hPp4_le, pow_nonneg hPp_nn 4]
      calc v x * (y x) ^ 3 * Pp x = v x * ((y x) ^ 3 * Pp x) := by ring
        _ ≤ v x * ((y x) ^ 4 + (P x) ^ 4) := mul_le_mul_of_nonneg_left h1 hv
        _ = v x * (y x) ^ 4 + v x * (P x) ^ 4 := by ring
    set I : ℝ := ∫ x, v x * (y x) ^ 3 * Pp x ∂μ
    set b : ℝ := ∫ x, v x * (Pp x) ^ 4 ∂μ
    have hI_nn : 0 ≤ I := by
      apply MeasureTheory.integral_nonneg_of_ae
      filter_upwards [hvy] with x ⟨hv, hy⟩
      have hPp_nn : 0 ≤ Pp x := le_max_right _ _
      positivity
    have hb_nn : 0 ≤ b := by
      apply MeasureTheory.integral_nonneg_of_ae
      filter_upwards [hvy] with x ⟨hv, _⟩
      have hPp_nn : 0 ≤ Pp x := le_max_right _ _
      positivity
    have hJP_le : J P ≤ 5 * I := by
      have h5 : J P = 5 * ∫ x, v x * (y x) ^ 3 * P x ∂μ := by
        dsimp [J]
        rw [← MeasureTheory.integral_const_mul]
        congr 1; funext x; ring
      rw [h5]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply MeasureTheory.integral_mono_ae hJP_int hJPp_int
      filter_upwards [hvy] with x ⟨hv, hy⟩
      have hle : P x ≤ Pp x := le_max_left _ _
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hscale : ∀ r : ℝ, 0 < r → 4 * r ^ 3 * I ≤ 3 * r ^ 4 * a + b := by
      intro r hr
      have h1 : 4 * r ^ 3 * I = ∫ x, 4 * r ^ 3 * (v x * (y x) ^ 3 * Pp x) ∂μ := by
        rw [MeasureTheory.integral_const_mul]
      have h2 : 3 * r ^ 4 * a + b = ∫ x, (3 * r ^ 4 * (v x * (y x) ^ 4) + v x * (Pp x) ^ 4) ∂μ := by
        rw [MeasureTheory.integral_add (hvy4.const_mul (3 * r ^ 4)) hPp4_int,
          MeasureTheory.integral_const_mul]
      rw [h1, h2]
      apply MeasureTheory.integral_mono_ae (hJPp_int.const_mul (4 * r ^ 3))
        ((hvy4.const_mul (3 * r ^ 4)).add hPp4_int)
      filter_upwards [hvy] with x ⟨hv, _⟩
      change 4 * r ^ 3 * (v x * (y x) ^ 3 * Pp x) ≤ 3 * r ^ 4 * (v x * (y x) ^ 4) + v x * (Pp x) ^ 4
      have hy := young4 (r * y x) (Pp x)
      rw [mul_pow, mul_pow] at hy
      have hmul := mul_le_mul_of_nonneg_left hy hv
      linarith
    have hI4 : I ^ 4 ≤ a ^ 3 * b := by
      by_cases ha0 : a = 0
      · have hI0 : I = 0 := by
          by_contra hne
          have hIpos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hne)
          set r : ℝ := max 1 (b / I + 1)
          have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hr1 : 1 ≤ r := le_max_left _ _
          have hr2 : b / I + 1 ≤ r := le_max_right _ _
          have hs := hscale r hr
          rw [ha0] at hs
          have hr_sq : r ≤ r ^ 2 := by nlinarith
          have hr3 : r ≤ r ^ 3 := by nlinarith
          have hb_lt : b < r * I := by
            have := (div_lt_iff₀ hIpos).mp (lt_of_lt_of_le (lt_add_one (b / I)) hr2)
            linarith
          nlinarith
        rw [hI0, ha0]; norm_num
      · by_cases hb0 : b = 0
        · have hI0 : I = 0 := by
            by_contra hne
            have hIpos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hne)
            have hapos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
            set r : ℝ := I / a
            have hr : 0 < r := div_pos hIpos hapos
            have hs := hscale r hr
            rw [hb0, add_zero] at hs
            have hra : r * a = I := div_mul_cancel₀ I ha0
            have h3 : 4 * r ^ 3 * I ≤ 3 * r ^ 3 * (r * a) := by linarith
            rw [hra] at h3
            have hr3pos : 0 < r ^ 3 := pow_pos hr 3
            nlinarith
          rw [hI0, hb0]; norm_num
        · have hapos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
          have hbpos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
          set r : ℝ := Real.sqrt (Real.sqrt (b / a))
          have hr2 : r ^ 2 = Real.sqrt (b / a) := Real.sq_sqrt (Real.sqrt_nonneg _)
          have hr4 : r ^ 4 = b / a := by
            rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hr2,
              Real.sq_sqrt (le_of_lt (div_pos hbpos hapos))]
          have hr : 0 < r := by
            apply Real.sqrt_pos.mpr
            apply Real.sqrt_pos.mpr
            exact div_pos hbpos hapos
          have hs := hscale r hr
          have h3ba : 3 * (b / a) * a = 3 * b := by
            rw [mul_assoc, div_mul_cancel₀ b ha0]
          rw [hr4, h3ba] at hs
          have hr3I : r ^ 3 * I ≤ b := by linarith
          have hpow4 : (r ^ 3 * I) ^ 4 ≤ b ^ 4 :=
            pow_le_pow_left₀ (by positivity) hr3I 4
          have hrew : (r ^ 3 * I) ^ 4 = (r ^ 4) ^ 3 * I ^ 4 := by ring
          rw [hrew, hr4] at hpow4
          have hdiv : (b / a) ^ 3 * I ^ 4 = b ^ 3 * I ^ 4 / a ^ 3 := by ring
          rw [hdiv] at hpow4
          have hmul : b ^ 3 * I ^ 4 ≤ b ^ 4 * a ^ 3 :=
            (div_le_iff₀ (pow_pos hapos 3)).mp hpow4
          have hb3pos : 0 < b ^ 3 := pow_pos hbpos 3
          nlinarith
    have hmax_le : max (J P) 0 ≤ 5 * I := max_le hJP_le (by linarith)
    have hmax4 : (max (J P) 0) ^ 4 ≤ (5 * I) ^ 4 :=
      pow_le_pow_left₀ (le_max_right _ _) hmax_le 4
    nlinarith [show (5 * I) ^ 4 = 625 * I ^ 4 by ring]
  constructor
  · intro P hP_meas hP4_int
    refine ⟨hmain P hP_meas hP4_int, ?_⟩
    have hneg_eq : J (fun x => -P x) = -(J P) := by
      dsimp [J]
      rw [← MeasureTheory.integral_neg]
      congr 1; funext x; ring
    have hneg_int : MeasureTheory.Integrable (fun x => v x * (-P x) ^ 4) μ := by
      have : (fun x => v x * (-P x) ^ 4) = fun x => v x * (P x) ^ 4 := by
        funext x; ring
      rw [this]
      exact hP4_int
    have h2 := hmain (fun x => -P x) hP_meas.neg hneg_int
    rw [hneg_eq] at h2
    exact h2
  · have h1 := hmain (fun _ => 1) MeasureTheory.aestronglyMeasurable_const (by
      simpa using hv_int)
    have h1_int : (∫ x, v x * (max (1 : ℝ) 0) ^ 4 ∂μ) = 1 / 2 := by
      simpa using hv_half
    rw [h1_int] at h1
    have ha_rat : a ≤ (443 : ℝ) / 10000 :=
      le_trans ha_ub (by norm_num)
    have ha3 : a ^ 3 ≤ ((443 : ℝ) / 10000) ^ 3 :=
      pow_le_pow_left₀ ha_nonneg ha_rat 3
    have hnum : 625 * ((443 : ℝ) / 10000) ^ 3 * (1 / 2) < (41 / 100 : ℝ) ^ 4 := by
      norm_num
    have hmax4_lt : (max (J (fun _ => 1)) 0) ^ 4 < (41 / 100 : ℝ) ^ 4 := by linarith
    by_contra hge
    have hge' : (41 / 100 : ℝ) ≤ J (fun _ => 1) := le_of_not_gt hge
    have hmax_ge : (41 / 100 : ℝ) ≤ max (J (fun _ => 1)) 0 :=
      le_trans hge' (le_max_left _ _)
    have hpow_ge : (41 / 100 : ℝ) ^ 4 ≤ (max (J (fun _ => 1)) 0) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hmax_ge 4
    linarith
