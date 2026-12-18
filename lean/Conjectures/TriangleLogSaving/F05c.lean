import Mathlib

theorem Conjectures.TriangleLogSaving.F05c : (RiemannHypothesis →
  ∀ (δ ε : ℝ), 0 < δ → δ < 1 / 4 → 0 < ε → ε < 1 / 4 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N θ : ℝ), 16 ≤ N → Real.rpow N (-1 + ε) ≤ θ → θ ≤ 1 / 8 →
      let z : ℝ := N * θ ^ 2
      1 ≤ z →
      let errBand : ℝ :=
        ∑ a ∈ Finset.Icc 1 ⌊Real.rpow N (1 / 2 : ℝ)⌋₊,
          Real.rpow (a : ℝ) (-3 / 2 : ℝ) *
            Real.rpow (max 1 (z ^ 2 / (a : ℝ))) (-1 / 4 - δ / 2)
      errBand ^ 2 ≤ C * Real.rpow z (-1 - δ)) := by
  intro _ δ ε hδ hδ' _ _
  let exponent := (-1 - δ) / 4
  let weight := fun a : ℕ => (a : ℝ) ^ (-3 / 2 - exponent)
  have hsum : Summable weight := Real.summable_nat_rpow.mpr (by unfold exponent; linarith)
  have hweight (a : ℕ) : 0 ≤ weight a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let total := ∑' a, weight a
  have htotal : 0 ≤ total := tsum_nonneg hweight
  refine ⟨(total + 1) ^ 2, by positivity, ?_⟩
  intro N θ _ _ _ z hz errBand
  have hzpos : 0 < z := by linarith
  let indices := Finset.Icc 1 ⌊Real.rpow N (1 / 2 : ℝ)⌋₊
  have hbound : errBand ≤ (total + 1) * (z ^ 2) ^ exponent := by
    calc
      errBand ≤ ∑ a ∈ indices, weight a * (z ^ 2) ^ exponent := by
        apply Finset.sum_le_sum
        intro a ha
        have hapos : 0 < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
        change (a : ℝ) ^ (-3 / 2 : ℝ) *
          (max 1 (z ^ 2 / (a : ℝ))) ^ (-1 / 4 - δ / 2) ≤ _
        calc
          _ ≤ (a : ℝ) ^ (-3 / 2 : ℝ) * (z ^ 2 / (a : ℝ)) ^ exponent := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
              (show -1 / 4 - δ / 2 ≤ exponent by unfold exponent; linarith)).trans
              (Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _)
                (by unfold exponent; linarith))
          _ = weight a * (z ^ 2) ^ exponent := by
            unfold weight
            rw [Real.div_rpow (sq_nonneg z) hapos.le, Real.rpow_sub hapos]
            ring
      _ = (∑ a ∈ indices, weight a) * (z ^ 2) ^ exponent := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((hsum.sum_le_tsum indices (fun a _ => hweight a)).trans (le_add_of_nonneg_right zero_le_one))
        (by positivity)
  have herr : 0 ≤ errBand := by
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  calc
    errBand ^ 2 ≤ ((total + 1) * (z ^ 2) ^ exponent) ^ 2 := pow_le_pow_left₀ herr hbound 2
    _ = (total + 1) ^ 2 * z ^ (-1 - δ) := by
      rw [mul_pow, ← Real.rpow_natCast_mul hzpos.le, ← Real.rpow_mul_natCast hzpos.le]
      congr 2
      unfold exponent
      push_cast
      ring
