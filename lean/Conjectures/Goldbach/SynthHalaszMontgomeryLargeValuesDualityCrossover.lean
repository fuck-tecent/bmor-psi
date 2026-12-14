import Mathlib

theorem Conjectures.Goldbach.SynthHalaszMontgomeryLargeValuesDualityCrossover : (letI := Classical.propDecidable;
∀ (N T G V R : ℝ), 0 < N → 0 < T → 0 < G → 0 < V → 0 ≤ R → R ≤ (N + R * Real.sqrt T) * G / V ^ 2 → 2 * G * Real.sqrt T ≤ V ^ 2 → R ≤ 2 * N * G / V ^ 2 ∧ (N < T → 2 * N * G / V ^ 2 < (N + T) * G / V ^ 2)) := by
  intro N T G V R hN hT hG hV hR h1 h2
  have hVne : V ≠ 0 := ne_of_gt hV
  have hV2 : (0 : ℝ) < V ^ 2 := by positivity
  have hsT : (0 : ℝ) ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hc : (0 : ℝ) < G / V ^ 2 := by positivity
  have h3 : 2 * (G / V ^ 2) * Real.sqrt T ≤ 1 := by
    have hdiv : 2 * G * Real.sqrt T / V ^ 2 ≤ 1 := by
      rw [div_le_one hV2]
      exact h2
    calc 2 * (G / V ^ 2) * Real.sqrt T = 2 * G * Real.sqrt T / V ^ 2 := by
          field_simp
          try ring
      _ ≤ 1 := hdiv
  have hsc : Real.sqrt T * (G / V ^ 2) ≤ 1 / 2 := by nlinarith [h3]
  have e1 : R ≤ N * (G / V ^ 2) + R * (Real.sqrt T * (G / V ^ 2)) := by
    have e : (N + R * Real.sqrt T) * G / V ^ 2 = N * (G / V ^ 2) + R * (Real.sqrt T * (G / V ^ 2)) := by
      field_simp
      try ring
    rw [e] at h1
    exact h1
  have hb : R * (Real.sqrt T * (G / V ^ 2)) ≤ R * (1 / 2) :=
    mul_le_mul_of_nonneg_left hsc hR
  constructor
  · have h4 : R ≤ N * (G / V ^ 2) + R * (1 / 2) := by linarith
    have h5 : R / 2 ≤ N * (G / V ^ 2) := by linarith
    calc R ≤ 2 * (N * (G / V ^ 2)) := by linarith
      _ = 2 * N * G / V ^ 2 := by
          field_simp
          try ring
  · intro hNT
    have hlt : 2 * N < N + T := by linarith
    have hmul : 2 * N * (G / V ^ 2) < (N + T) * (G / V ^ 2) := by
      exact mul_lt_mul_of_pos_right hlt hc
    calc 2 * N * G / V ^ 2 = 2 * N * (G / V ^ 2) := by
          field_simp
          try ring
      _ < (N + T) * (G / V ^ 2) := hmul
      _ = (N + T) * G / V ^ 2 := by
          field_simp
          try ring
