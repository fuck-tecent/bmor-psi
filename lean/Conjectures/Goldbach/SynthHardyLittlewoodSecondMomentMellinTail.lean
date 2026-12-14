import Mathlib

theorem Conjectures.Goldbach.SynthHardyLittlewoodSecondMomentMellinTail : (letI := Classical.propDecidable;
∀ (C_HL T₀ : ℝ) (K : ℕ), 0 < C_HL → 2 ≤ T₀ → 1 ≤ K → Finset.sum (Finset.range K) (fun j => 2 * C_HL * Real.log ((2 : ℝ) ^ (j + 1) * T₀) / ((2 : ℝ) ^ j * T₀)) ≤ 4 * C_HL * Real.log (4 * T₀) / T₀) := by
  intro C_HL T₀ K hC hT hK
  have hTpos : (0 : ℝ) < T₀ := by linarith
  have hT1 : (1 : ℝ) < T₀ := by linarith
  have hlogT : (0 : ℝ) < Real.log T₀ := Real.log_pos hT1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hG : ∀ K : ℕ, (∑ j ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ j) = 2 - 2 / (2 : ℝ) ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
        field_simp
        ring
  have hF : ∀ K : ℕ, (∑ j ∈ Finset.range K, ((j : ℝ) + 1) / (2 : ℝ) ^ j) =
      4 - (2 * (K : ℝ) + 4) / (2 : ℝ) ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
  have hterm : ∀ j : ℕ, 2 * C_HL * Real.log ((2 : ℝ) ^ (j + 1) * T₀) / ((2 : ℝ) ^ j * T₀) =
      (2 * C_HL / T₀) * ((((j : ℝ) + 1) * Real.log 2 + Real.log T₀) / (2 : ℝ) ^ j) := by
    intro j
    have hlog : Real.log ((2 : ℝ) ^ (j + 1) * T₀) = ((j : ℝ) + 1) * Real.log 2 + Real.log T₀ := by
      rw [Real.log_mul (by positivity : ((2 : ℝ) ^ (j + 1)) ≠ 0) (ne_of_gt hTpos), Real.log_pow]
      push_cast
      ring
    rw [hlog]
    field_simp
  have hsplit : ∀ j : ℕ, ((((j : ℝ) + 1) * Real.log 2 + Real.log T₀) / (2 : ℝ) ^ j) =
      Real.log 2 * (((j : ℝ) + 1) / (2 : ℝ) ^ j) + Real.log T₀ * ((1 : ℝ) / (2 : ℝ) ^ j) := by
    intro j
    field_simp
  have hsum_eq : (∑ j ∈ Finset.range K, 2 * C_HL * Real.log ((2 : ℝ) ^ (j + 1) * T₀) / ((2 : ℝ) ^ j * T₀))
      = (2 * C_HL / T₀) * (Real.log 2 * (∑ j ∈ Finset.range K, ((j : ℝ) + 1) / (2 : ℝ) ^ j) +
          Real.log T₀ * (∑ j ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ j)) := by
    simp_rw [hterm, hsplit]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hA : (0 : ℝ) ≤ 2 * C_HL / T₀ := by positivity
  have hle1 : (∑ j ∈ Finset.range K, ((j : ℝ) + 1) / (2 : ℝ) ^ j) ≤ 4 := by
    rw [hF K]
    have hp : (0 : ℝ) ≤ (2 * (K : ℝ) + 4) / (2 : ℝ) ^ K := by positivity
    linarith
  have hle2 : (∑ j ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ j) ≤ 2 := by
    rw [hG K]
    have hp : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ K := by positivity
    linarith
  calc (∑ j ∈ Finset.range K, 2 * C_HL * Real.log ((2 : ℝ) ^ (j + 1) * T₀) / ((2 : ℝ) ^ j * T₀))
      = (2 * C_HL / T₀) * (Real.log 2 * (∑ j ∈ Finset.range K, ((j : ℝ) + 1) / (2 : ℝ) ^ j) +
          Real.log T₀ * (∑ j ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ j)) := hsum_eq
    _ ≤ (2 * C_HL / T₀) * (Real.log 2 * 4 + Real.log T₀ * 2) := by
        apply mul_le_mul_of_nonneg_left _ hA
        nlinarith [hle1, hle2, hlog2, hlogT]
    _ = 4 * C_HL * Real.log (4 * T₀) / T₀ := by
        have hlog4T : Real.log (4 * T₀) = Real.log 4 + Real.log T₀ :=
          Real.log_mul (by norm_num) (ne_of_gt hTpos)
        rw [hlog4T, hlog4]
        field_simp
        ring
