import Mathlib

theorem Conjectures.JoshiAbc.LlzFreyArchimedeanIntegral : (∃ K : ℝ, 0 < K ∧ ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
  let f : ℝ → ℝ := fun t => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹
  MeasureTheory.IntegrableOn f (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), f t) ≤ K * Real.log (2*(a+b)) / Real.sqrt (a+b)) := by
  refine ⟨5, by norm_num, ?_⟩
  intro a b ha hb
  dsimp only
  have hab : 0 < a + b := by linarith
  have hab2 : (2:ℝ) ≤ a + b := by linarith
  have hab1 : (1:ℝ) < a + b := by linarith
  have ha0 : 0 < a := by linarith
  have haab : 0 < a * (a+b) := mul_pos ha0 hab
  -- Piece 1 : (0, 1]
  have hle1 : ∀ t ∈ Set.Ioc (0:ℝ) 1,
      (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹ ≤ (Real.sqrt (a*(a+b)))⁻¹ * t ^ (-(1/2):ℝ) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hXpos : 0 < t * (t+a) * (t+a+b) := by
      have h1 : 0 < t + a := by linarith
      have h2 : 0 < t + a + b := by linarith
      exact mul_pos (mul_pos ht0 h1) h2
    have hYpos : 0 < t * (a*(a+b)) := mul_pos ht0 haab
    have hsub : a * (a+b) ≤ (t+a) * (t+a+b) := by
      have h1 : a ≤ t + a := by linarith
      have h2 : a + b ≤ t + a + b := by linarith
      exact mul_le_mul h1 h2 (by linarith) (by linarith)
    have hprod : t * (a*(a+b)) ≤ t * (t+a) * (t+a+b) := by
      calc t * (a*(a+b)) = t * (a * (a+b)) := by ring
        _ ≤ t * ((t+a) * (t+a+b)) := mul_le_mul_of_nonneg_left hsub ht0.le
        _ = t * (t+a) * (t+a+b) := by ring
    have hsqrt_le : Real.sqrt (t * (a*(a+b))) ≤ Real.sqrt (t * (t+a) * (t+a+b)) :=
      Real.sqrt_le_sqrt hprod
    have hinv : (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹
        ≤ (Real.sqrt (t * (a*(a+b))))⁻¹ := by
      rw [inv_le_inv₀ (Real.sqrt_pos.2 hXpos) (Real.sqrt_pos.2 hYpos)]
      exact hsqrt_le
    have hspl : (Real.sqrt (t * (a*(a+b))))⁻¹
        = (Real.sqrt (a*(a+b)))⁻¹ * t ^ (-(1/2):ℝ) := by
      rw [Real.sqrt_mul ht0.le (a*(a+b)), mul_inv, Real.sqrt_eq_rpow,
        ← Real.rpow_neg ht0.le (1/2), mul_comm]
    exact hinv.trans_eq hspl
  have hintg1 : MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.sqrt (a*(a+b)))⁻¹ * t ^ (-(1/2):ℝ)) (Set.Ioc (0:ℝ) 1) := by
    have h : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-(1/2):ℝ)) (Set.Ioc (0:ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2)) (a := 0) (b := 1))
    exact h.const_mul _
  have hint1 : MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹) (Set.Ioc (0:ℝ) 1) := by
    refine MeasureTheory.Integrable.mono' hintg1
      (Measurable.aestronglyMeasurable (by measurability)) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle1 t ht
  have hvalp1 : (∫ t in Set.Ioc (0:ℝ) 1, (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
      ≤ 2 / Real.sqrt (a+b) := by
    have hval2 : (∫ t in (0:ℝ)..1, t ^ (-(1/2):ℝ)) = 2 := by
      rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2)))]
      rw [show (-(1/2):ℝ) + 1 = 1/2 by norm_num]
      rw [Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0), Real.one_rpow]
      norm_num
    have hcongr : (∫ t in Set.Ioc (0:ℝ) 1, (Real.sqrt (a*(a+b)))⁻¹ * t ^ (-(1/2):ℝ))
        = (Real.sqrt (a*(a+b)))⁻¹ * (∫ t in (0:ℝ)..1, t ^ (-(1/2):ℝ)) := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      exact (intervalIntegral.integral_of_le zero_le_one).symm
    have hmono : (∫ t in Set.Ioc (0:ℝ) 1, (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        ≤ ∫ t in Set.Ioc (0:ℝ) 1, (Real.sqrt (a*(a+b)))⁻¹ * t ^ (-(1/2):ℝ) := by
      apply MeasureTheory.integral_mono_ae hint1 hintg1
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      exact hle1 t ht
    have hfinal : (Real.sqrt (a*(a+b)))⁻¹ * 2 ≤ 2 / Real.sqrt (a+b) := by
      have h1 : Real.sqrt (a+b) ≤ Real.sqrt (a*(a+b)) := by
        apply Real.sqrt_le_sqrt
        nlinarith [ha, hab]
      have h2 : (Real.sqrt (a*(a+b)))⁻¹ ≤ (Real.sqrt (a+b))⁻¹ := by
        rw [inv_le_inv₀ (Real.sqrt_pos.2 haab) (Real.sqrt_pos.2 hab)]
        exact h1
      have h3 : (Real.sqrt (a+b))⁻¹ * 2 = 2 / Real.sqrt (a+b) := by
        rw [div_eq_mul_inv, mul_comm]
      calc (Real.sqrt (a*(a+b)))⁻¹ * 2 ≤ (Real.sqrt (a+b))⁻¹ * 2 :=
            mul_le_mul_of_nonneg_right h2 (by norm_num)
        _ = 2 / Real.sqrt (a+b) := h3
    calc (∫ t in Set.Ioc (0:ℝ) 1, (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        ≤ ∫ t in Set.Ioc (0:ℝ) 1, (Real.sqrt (a*(a+b)))⁻¹ * t ^ (-(1/2):ℝ) := hmono
      _ = (Real.sqrt (a*(a+b)))⁻¹ * (∫ t in (0:ℝ)..1, t ^ (-(1/2):ℝ)) := hcongr
      _ = (Real.sqrt (a*(a+b)))⁻¹ * 2 := by rw [hval2]
      _ ≤ 2 / Real.sqrt (a+b) := hfinal
  -- Piece 2 : (1, a+b]
  have hle2 : ∀ t ∈ Set.Ioc (1:ℝ) (a+b),
      (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹ ≤ (Real.sqrt (a+b))⁻¹ * t⁻¹ := by
    intro t ht
    have ht1 : (1:ℝ) < t := ht.1
    have ht0 : 0 < t := by linarith
    have hXpos : 0 < t * (t+a) * (t+a+b) := by
      have h1 : 0 < t + a := by linarith
      have h2 : 0 < t + a + b := by linarith
      exact mul_pos (mul_pos ht0 h1) h2
    have hYpos : 0 < t * (t * (a+b)) := by positivity
    have hsub : t * (a+b) ≤ (t+a) * (t+a+b) := by
      have h1 : t ≤ t + a := by linarith
      have h2 : a + b ≤ t + a + b := by linarith
      exact mul_le_mul h1 h2 (by linarith) (by linarith)
    have hprod : t * (t * (a+b)) ≤ t * (t+a) * (t+a+b) := by
      calc t * (t * (a+b)) = t * (t * (a+b)) := by ring
        _ ≤ t * ((t+a) * (t+a+b)) := mul_le_mul_of_nonneg_left hsub ht0.le
        _ = t * (t+a) * (t+a+b) := by ring
    have hsqrt_le : Real.sqrt (t * (t * (a+b))) ≤ Real.sqrt (t * (t+a) * (t+a+b)) :=
      Real.sqrt_le_sqrt hprod
    have hinv : (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹
        ≤ (Real.sqrt (t * (t * (a+b))))⁻¹ := by
      rw [inv_le_inv₀ (Real.sqrt_pos.2 hXpos) (Real.sqrt_pos.2 hYpos)]
      exact hsqrt_le
    have hsq : Real.sqrt (t * (t * (a+b))) = t * Real.sqrt (a+b) := by
      rw [show t * (t * (a+b)) = t^2 * (a+b) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq ht0.le]
    have hspl : (Real.sqrt (t * (t * (a+b))))⁻¹ = t⁻¹ * (Real.sqrt (a+b))⁻¹ := by
      rw [hsq, mul_inv]
    refine hinv.trans_eq ?_
    rw [hspl, mul_comm]
  have hintg2 : MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.sqrt (a+b))⁻¹ * t⁻¹) (Set.Ioc (1:ℝ) (a+b)) := by
    have hbase : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume 1 (a+b) := by
      rw [intervalIntegrable_inv_iff]
      right
      simp only [Set.uIcc_of_le (le_of_lt hab1)]
      intro h
      linarith [h.1]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hab1)).1 (hbase.const_mul _)
  have hint2 : MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹) (Set.Ioc (1:ℝ) (a+b)) := by
    refine MeasureTheory.Integrable.mono' hintg2
      (Measurable.aestronglyMeasurable (by measurability)) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle2 t ht
  have hvalp2 : (∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
      ≤ Real.log (a+b) / Real.sqrt (a+b) := by
    have hv : (∫ t in (1:ℝ)..(a+b), t⁻¹) = Real.log (a+b) := by
      rw [integral_inv_of_pos zero_lt_one hab]
      norm_num
    have hcongr : (∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (a+b))⁻¹ * t⁻¹)
        = (Real.sqrt (a+b))⁻¹ * (∫ t in (1:ℝ)..(a+b), t⁻¹) := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      exact (intervalIntegral.integral_of_le (le_of_lt hab1)).symm
    have hmono : (∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        ≤ ∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (a+b))⁻¹ * t⁻¹ := by
      apply MeasureTheory.integral_mono_ae hint2 hintg2
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      exact hle2 t ht
    have hfinal : (Real.sqrt (a+b))⁻¹ * Real.log (a+b) = Real.log (a+b) / Real.sqrt (a+b) := by
      rw [div_eq_mul_inv, mul_comm]
    calc (∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        ≤ ∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (a+b))⁻¹ * t⁻¹ := hmono
      _ = (Real.sqrt (a+b))⁻¹ * (∫ t in (1:ℝ)..(a+b), t⁻¹) := hcongr
      _ = (Real.sqrt (a+b))⁻¹ * Real.log (a+b) := by rw [hv]
      _ = Real.log (a+b) / Real.sqrt (a+b) := hfinal
  -- Piece 3 : (a+b, infinity)
  have hle3 : ∀ t ∈ Set.Ioi (a+b),
      (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹ ≤ t ^ (-(3:ℝ)/2) := by
    intro t ht
    have ht' : a + b < t := ht
    have ht0 : 0 < t := by linarith
    have hXpos : 0 < t * (t+a) * (t+a+b) := by
      have h1 : 0 < t + a := by linarith
      have h2 : 0 < t + a + b := by linarith
      exact mul_pos (mul_pos ht0 h1) h2
    have hcube : t ^ 3 ≤ t * (t+a) * (t+a+b) := by
      have h1 : t * t ≤ t * (t + a) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      have h2 : t * (t + a) ≤ t * (t + a + b) :=
        mul_le_mul_of_nonneg_left (by linarith) ht0.le
      calc t ^ 3 = t * t * t := by ring
        _ ≤ t * (t + a) * t := mul_le_mul_of_nonneg_right h1 ht0.le
        _ ≤ t * (t + a) * (t + a + b) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3pos : 0 < t ^ 3 := by positivity
    have hsqrt : Real.sqrt (t ^ 3) ≤ Real.sqrt (t * (t+a) * (t+a+b)) :=
      Real.sqrt_le_sqrt hcube
    have hinv : (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹ ≤ (Real.sqrt (t ^ 3))⁻¹ := by
      rw [inv_le_inv₀ (Real.sqrt_pos.2 hXpos) (Real.sqrt_pos.2 h3pos)]
      exact hsqrt
    have hright : (Real.sqrt (t ^ 3))⁻¹ = t ^ (-(3:ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
      rw [← Real.rpow_natCast (x := t) (n := 3), ← Real.rpow_mul ht0.le]
      norm_num
    exact hinv.trans_eq hright
  have hintg3 : MeasureTheory.IntegrableOn
      (fun t : ℝ => t ^ (-(3:ℝ)/2)) (Set.Ioi (a+b)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hab
  have hint3 : MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹) (Set.Ioi (a+b)) := by
    refine MeasureTheory.Integrable.mono' hintg3
      (Measurable.aestronglyMeasurable (by measurability)) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle3 t ht
  have hvalp3 : (∫ t in Set.Ioi (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
      ≤ 2 / Real.sqrt (a+b) := by
    have hval : (∫ t in Set.Ioi (a+b), t ^ (-(3:ℝ)/2)) = 2 / Real.sqrt (a+b) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-(3:ℝ)/2) < -1) hab]
      rw [show (-(3:ℝ)/2 + 1) = -(1/2) by norm_num]
      rw [Real.rpow_neg hab.le (1/2), Real.sqrt_eq_rpow]
      ring_nf
    have hmono : (∫ t in Set.Ioi (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        ≤ ∫ t in Set.Ioi (a+b), t ^ (-(3:ℝ)/2) := by
      apply MeasureTheory.integral_mono_ae hint3 hintg3
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact hle3 t ht
    exact hmono.trans_eq hval
  -- Combine
  have hdisj1 : Disjoint (Set.Ioc (0:ℝ) 1) (Set.Ioc (1:ℝ) (a+b)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have hdisj2 : Disjoint (Set.Ioc (0:ℝ) 1 ∪ Set.Ioc (1:ℝ) (a+b)) (Set.Ioi (a+b)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have hx2 : a + b < x := hx'
    rcases hx with h | h
    · linarith [h.2, hx2]
    · linarith [h.2, hx2]
  have hun : Set.Ioc (0:ℝ) 1 ∪ Set.Ioc (1:ℝ) (a+b) ∪ Set.Ioi (a+b) = Set.Ioi (0:ℝ) := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · intro h
      rcases h with h | h
      · rcases h with h | h
        · exact h.1
        · exact lt_trans zero_lt_one h.1
      · linarith [hab, h]
    · intro h
      by_cases h1 : t ≤ 1
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · have h1' : 1 < t := lt_of_not_ge h1
        by_cases h2 : t ≤ a+b
        · exact Or.inl (Or.inr ⟨h1', h2⟩)
        · exact Or.inr (lt_of_not_ge h2)
  have hint12 : MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
      (Set.Ioc (0:ℝ) 1 ∪ Set.Ioc (1:ℝ) (a+b)) := hint1.union hint2
  have hdecomp : (∫ t in Set.Ioi (0:ℝ), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
      = (∫ t in Set.Ioc (0:ℝ) 1, (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        + (∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        + (∫ t in Set.Ioi (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹) := by
    rw [← hun]
    rw [MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioi hint12 hint3]
    rw [MeasureTheory.setIntegral_union hdisj1 measurableSet_Ioc hint1 hint2]
  have hintmain : MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹) (Set.Ioi 0) := by
    rw [← hun]
    exact hint12.union hint3
  constructor
  · exact hintmain
  · have hnum : 4 + Real.log (a+b) ≤ 5 * Real.log (2*(a+b)) := by
      have hlog2 : (0.69:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hL : Real.log 2 ≤ Real.log (a+b) := Real.log_le_log (by norm_num) hab2
      have hmul : Real.log (2*(a+b)) = Real.log 2 + Real.log (a+b) :=
        Real.log_mul (by norm_num) (ne_of_gt hab)
      rw [hmul]
      nlinarith
    have hsum : 2 / Real.sqrt (a+b) + Real.log (a+b) / Real.sqrt (a+b)
        + 2 / Real.sqrt (a+b) = (4 + Real.log (a+b)) / Real.sqrt (a+b) := by
      field_simp
      ring
    calc (∫ t in Set.Ioi (0:ℝ), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        = (∫ t in Set.Ioc (0:ℝ) 1, (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
          + (∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
          + (∫ t in Set.Ioi (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹) := hdecomp
      _ ≤ 2 / Real.sqrt (a+b) + Real.log (a+b) / Real.sqrt (a+b) + 2 / Real.sqrt (a+b) := by
          linarith [hvalp1, hvalp2, hvalp3]
      _ = (4 + Real.log (a+b)) / Real.sqrt (a+b) := hsum
      _ ≤ 5 * Real.log (2*(a+b)) / Real.sqrt (a+b) :=
          div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
