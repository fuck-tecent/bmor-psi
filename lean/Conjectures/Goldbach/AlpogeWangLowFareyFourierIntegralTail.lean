import Mathlib

open MeasureTheory Set Pointwise

theorem Conjectures.Goldbach.AlpogeWangLowFareyFourierIntegralTail : (by
  classical
  exact
    ∀ (F : ℝ → ℂ) (A S C : ℝ) (k : ℕ),
      Continuous F → 0 < A → 0 < S → 0 ≤ C → 1 ≤ k →
      (∀ t : ℝ, A < |t| → ‖F t‖ ≤ C * (S / |t|)^k) →
      MeasureTheory.IntegrableOn (fun t : ℝ => ‖F t‖^2) {t | A < |t|} ∧
      (∫ t in {t : ℝ | A < |t|}, ‖F t‖^2) ≤
        2 * C^2 * S^(2*k) / (((2*(k : ℝ)-1)) * A^(2*k-1))) := by
  intro F A S C k hF hA hS hC hk hdec
  set φ : ℝ → ℝ := fun t => ‖F t‖ ^ 2 with hφ
  set s : Set ℝ := {t | A < |t|} with hs
  set g : ℝ → ℝ := fun t => C ^ 2 * S ^ (2 * k) * |t| ^ (-(2 * (k : ℝ))) with hg
  have hsplit : s = Set.Ioi A ∪ Set.Iio (-A) := by
    ext t
    rw [hs]
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hmeas_s : MeasurableSet s := by
    rw [hsplit]
    exact measurableSet_Ioi.union measurableSet_Iio
  have hpt : ∀ t ∈ s, φ t ≤ g t := by
    intro t ht
    have htA : A < |t| := by simpa [hs] using ht
    have habs : 0 < |t| := lt_trans hA htA
    have h1 : φ t ≤ (C * (S / |t|) ^ k) ^ 2 := by
      rw [hφ]
      exact pow_le_pow_left₀ (norm_nonneg _) (hdec t htA) 2
    have hpow : |t| ^ (-(2 * (k : ℝ))) = (|t| ^ (2 * k))⁻¹ := by
      rw [Real.rpow_neg habs.le]
      have hcast2 : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
      rw [hcast2, Real.rpow_natCast]
    calc φ t ≤ (C * (S / |t|) ^ k) ^ 2 := h1
      _ = C ^ 2 * (S / |t|) ^ (2 * k) := by
          rw [mul_pow]
          congr 1
          rw [← pow_mul, Nat.mul_comm]
      _ = C ^ 2 * (S ^ (2 * k) / |t| ^ (2 * k)) := by rw [div_pow]
      _ = C ^ 2 * S ^ (2 * k) * (|t| ^ (2 * k))⁻¹ := by
          rw [div_eq_mul_inv]; ring
      _ = g t := by rw [hg, ← hpow]
  have hr : (-(2 * (k : ℝ))) < (-1 : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hbase : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-(2 * (k : ℝ)))) (Set.Ioi A) :=
    integrableOn_Ioi_rpow_of_lt hr hA
  have hbase_c : MeasureTheory.IntegrableOn
      (fun t : ℝ => C ^ 2 * S ^ (2 * k) * t ^ (-(2 * (k : ℝ)))) (Set.Ioi A) :=
    MeasureTheory.Integrable.const_mul hbase (C ^ 2 * S ^ (2 * k))
  have hneg_c : MeasureTheory.IntegrableOn
      (fun t : ℝ => C ^ 2 * S ^ (2 * k) * (-t) ^ (-(2 * (k : ℝ)))) (Set.Iio (-A)) := by
    have hneg : MeasureTheory.IntegrableOn (fun x : ℝ => (-x) ^ (-(2 * (k : ℝ)))) (-(Set.Ioi A)) :=
      hbase.comp_neg
    rw [Set.neg_Ioi] at hneg
    exact MeasureTheory.Integrable.const_mul hneg (C ^ 2 * S ^ (2 * k))
  have hg1 : MeasureTheory.IntegrableOn g (Set.Ioi A) := by
    refine hbase_c.congr_fun ?_ measurableSet_Ioi
    intro t ht
    rw [Set.mem_Ioi] at ht
    rw [hg]
    simp only []
    rw [abs_of_pos (lt_trans hA ht)]
  have hg2 : MeasureTheory.IntegrableOn g (Set.Iio (-A)) := by
    refine hneg_c.congr_fun ?_ measurableSet_Iio
    intro t ht
    rw [Set.mem_Iio] at ht
    rw [hg]
    simp only []
    have h : |t| = -t := abs_of_neg (lt_trans ht (by linarith))
    rw [h]
  have hg_s : MeasureTheory.IntegrableOn g s := by
    rw [hsplit]
    exact MeasureTheory.IntegrableOn.union hg1 hg2
  have I1 : ∫ t in Set.Ioi A, g t
      = C ^ 2 * S ^ (2 * k) * ∫ t in Set.Ioi A, t ^ (-(2 * (k : ℝ))) := by
    have hcongr : ∫ t in Set.Ioi A, g t
        = ∫ t in Set.Ioi A, (fun t : ℝ => C ^ 2 * S ^ (2 * k) * t ^ (-(2 * (k : ℝ)))) t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      rw [Set.mem_Ioi] at ht
      rw [hg]
      simp only []
      rw [abs_of_pos (lt_trans hA ht)]
    rw [hcongr, MeasureTheory.integral_const_mul]
  have hEven : ∀ x : ℝ, g (-x) = g x := by
    intro x
    rw [hg]
    simp only []
    rw [abs_neg]
  have I2 : ∫ t in Set.Iio (-A), g t
      = C ^ 2 * S ^ (2 * k) * ∫ t in Set.Ioi A, t ^ (-(2 * (k : ℝ))) := by
    have h1 : ∫ t in Set.Iio (-A), g t = ∫ t in Set.Iic (-A), g t := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio]
    have h2 : ∫ t in Set.Ioi A, g (-t) = ∫ t in Set.Iic (-A), g t :=
      integral_comp_neg_Ioi A g
    have h3 : ∫ t in Set.Ioi A, g (-t) = ∫ t in Set.Ioi A, g t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
      intro t _
      exact hEven t
    calc ∫ t in Set.Iio (-A), g t = ∫ t in Set.Iic (-A), g t := h1
      _ = ∫ t in Set.Ioi A, g (-t) := h2.symm
      _ = ∫ t in Set.Ioi A, g t := h3
      _ = C ^ 2 * S ^ (2 * k) * ∫ t in Set.Ioi A, t ^ (-(2 * (k : ℝ))) := I1
  have hdisj : Disjoint (Set.Ioi A) (Set.Iio (-A)) := by
    rw [Set.disjoint_left]
    intro x hx hx2
    rw [Set.mem_Ioi] at hx
    rw [Set.mem_Iio] at hx2
    linarith
  have hInt : ∫ t in s, g t
      = 2 * (C ^ 2 * S ^ (2 * k) * ∫ t in Set.Ioi A, t ^ (-(2 * (k : ℝ)))) := by
    have hun : ∫ t in s, g t = (∫ t in Set.Ioi A, g t) + (∫ t in Set.Iio (-A), g t) := by
      rw [hsplit]
      rw [MeasureTheory.setIntegral_union hdisj measurableSet_Iio hg1 hg2]
    rw [hun, I1, I2]
    ring
  have hfin : ∫ t in Set.Ioi A, t ^ (-(2 * (k : ℝ))) = (A ^ (2 * k - 1))⁻¹ / (2 * (k : ℝ) - 1) := by
    rw [integral_Ioi_rpow_of_lt hr hA]
    rw [show (-(2 * (k : ℝ)) + 1) = 1 - 2 * (k : ℝ) by ring]
    have hstep : A ^ (1 - 2 * (k : ℝ)) = (A ^ (2 * k - 1))⁻¹ := by
      rw [show (1 : ℝ) - 2 * (k : ℝ) = -(2 * (k : ℝ) - 1) by ring]
      rw [Real.rpow_neg hA.le]
      congr 1
      have hle : 1 ≤ 2 * k := by omega
      have hy : 2 * (k : ℝ) - 1 = ((2 * k - 1 : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hle]
        ring
      rw [hy, Real.rpow_natCast]
    rw [hstep]
    rw [show (1 : ℝ) - 2 * (k : ℝ) = -(2 * (k : ℝ) - 1) by ring]
    rw [neg_div_neg_eq]
  have hφ_int : MeasureTheory.IntegrableOn φ s := by
    have hg_int : MeasureTheory.Integrable g (volume.restrict s) := hg_s
    have hmeasφ : MeasureTheory.AEStronglyMeasurable φ (volume.restrict s) := by
      rw [hφ]
      exact (hF.norm.pow 2).aestronglyMeasurable
    have hae : ∀ᵐ t ∂(volume.restrict s), ‖φ t‖ ≤ g t := by
      filter_upwards [MeasureTheory.ae_restrict_mem hmeas_s] with t ht
      have h1 : 0 ≤ φ t := by rw [hφ]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg h1]
      exact hpt t ht
    exact MeasureTheory.Integrable.mono' hg_int hmeasφ hae
  refine ⟨hφ_int, ?_⟩
  have hmono : ∫ t in s, φ t ≤ ∫ t in s, g t := by
    have hae : ∀ᵐ t ∂(volume.restrict s), φ t ≤ g t := by
      filter_upwards [MeasureTheory.ae_restrict_mem hmeas_s] with t ht
      exact hpt t ht
    exact MeasureTheory.integral_mono_ae hφ_int hg_s hae
  calc ∫ t in s, φ t ≤ ∫ t in s, g t := hmono
    _ = 2 * (C ^ 2 * S ^ (2 * k) * ∫ t in Set.Ioi A, t ^ (-(2 * (k : ℝ)))) := hInt
    _ = 2 * (C ^ 2 * S ^ (2 * k) * ((A ^ (2 * k - 1))⁻¹ / (2 * (k : ℝ) - 1))) := by rw [hfin]
    _ = 2 * C ^ 2 * S ^ (2 * k) / ((2 * (k : ℝ) - 1) * A ^ (2 * k - 1)) := by
        rw [div_eq_mul_inv]
        rw [div_eq_mul_inv, mul_inv]
        ring
