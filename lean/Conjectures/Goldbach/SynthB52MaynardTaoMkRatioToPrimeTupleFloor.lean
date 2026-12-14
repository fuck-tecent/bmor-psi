import Mathlib

theorem Conjectures.Goldbach.SynthB52MaynardTaoMkRatioToPrimeTupleFloor : (letI := Classical.propDecidable;
∀ (theta I_k J_k : ℝ) (m : ℕ),
  0 < theta → theta ≤ 1 → 0 < I_k → 0 < J_k → 1 ≤ m →
  let M_k : ℝ := I_k / J_k
  (0 < theta * I_k - 2 * (m : ℝ) * J_k ↔ 2 * (m : ℝ) / theta < M_k) ∧
  (theta = 1 / 2 → 4 * (m : ℝ) < M_k →
    theta * I_k - 2 * (m : ℝ) * J_k = (1 / 2) * J_k * (M_k - 4 * (m : ℝ)) ∧
    0 < theta * I_k - 2 * (m : ℝ) * J_k)) := by
  intro theta I_k J_k m hth hth1 hI hJ hm
  dsimp only
  have hJne : J_k ≠ 0 := ne_of_gt hJ
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      rw [div_lt_iff₀ hth, div_mul_eq_mul_div, lt_div_iff₀ hJ]
      linarith
    · intro h
      rw [div_lt_iff₀ hth, div_mul_eq_mul_div, lt_div_iff₀ hJ] at h
      linarith
  · intro hth_eq hM
    subst hth_eq
    have hEq : (1 / 2 : ℝ) * I_k - 2 * (m : ℝ) * J_k = (1 / 2) * J_k * (I_k / J_k - 4 * (m : ℝ)) := by
      field_simp
      ring
    refine ⟨hEq, ?_⟩
    rw [hEq]
    have h1 : 0 < I_k / J_k - 4 * (m : ℝ) := by linarith
    have h2 : (0 : ℝ) < (1 / 2) * J_k := by linarith
    exact mul_pos h2 h1
