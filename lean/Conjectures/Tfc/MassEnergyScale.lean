import Mathlib.Analysis.MeanInequalities

theorem Conjectures.Tfc.MassEnergyScale : (by
    classical
    exact ∀ a b β : ℝ, 0 < a → 0 < b → 0 < β → β < 1 → let y := (b * β / a) ^ ((1 - β)⁻¹); 0 < y ∧ ∀ z : ℝ, 0 < z → z ≠ y → a*y - b*y^β < a*z - b*z^β) := by
  intro a b β ha hb hβ0 hβ1
  dsimp only
  set y : ℝ := (b * β / a) ^ ((1 - β)⁻¹)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hbase : 0 < b * β / a := by positivity
  have hy : 0 < y := Real.rpow_pos_of_pos hbase _
  refine ⟨hy, fun z hz hzy => ?_⟩
  have ht0 : 0 ≤ z / y := by positivity
  have htne : z / y ≠ 1 := fun h => hzy ((div_eq_one_iff_eq hy.ne').mp h)
  have hgm := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hβ0 h1β ht0 zero_le_one
    (by ring)).mpr htne
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hz.le hy.le] at hgm
  have hy_pow : y ^ (1 - β) = b * β / a := by
    dsimp only [y]
    rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ h1β.ne', Real.rpow_one]
  have hyβ : 0 < y ^ β := Real.rpow_pos_of_pos hy β
  have hrel : b * β * y ^ β = a * y := by
    have h1 : y ^ (1 - β) * y ^ β = y := by
      rw [← Real.rpow_add hy, sub_add_cancel, Real.rpow_one]
    have h2 : (b * β / a) * y ^ β = y := by
      rw [← hy_pow, h1]
    have h3 : a * ((b * β / a) * y ^ β) = a * y := congrArg (a * ·) h2
    rw [← mul_assoc, mul_div_cancel₀ _ ha.ne'] at h3
    exact h3
  have hmul : (z ^ β / y ^ β) * (b * y ^ β) < (β * (z / y) + (1 - β)) * (b * y ^ β) :=
    mul_lt_mul_of_pos_right hgm (by positivity)
  have hlhs : (z ^ β / y ^ β) * (b * y ^ β) = b * z ^ β := by
    field_simp [hyβ.ne']
  have hrhs : (β * (z / y) + (1 - β)) * (b * y ^ β) = a * z - a * y + b * y ^ β := by
    have hstep1 : (β * (z / y) + (1 - β)) * (b * y ^ β) =
        (b * β * y ^ β) * (z / y) - (b * β * y ^ β) + b * y ^ β := by ring
    rw [hstep1, hrel]
    have hstep2 : a * y * (z / y) = a * z := by
      field_simp [hy.ne']
    linarith
  linarith
