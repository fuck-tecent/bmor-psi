import Mathlib


theorem Conjectures.Goldbach.SynthB50SchmidtVsWeylSampleSizeLowerBarrier : (letI := Classical.propDecidable;
∀ (N D_N c_S C_W eps : ℝ) (k : ℕ),
  3 ≤ N → 1 ≤ k → 0 < c_S → 0 < C_W → 0 < eps →
  (c_S * Real.log N / N ≤ D_N) →
  (D_N ≤ C_W * (Real.log N) ^ k / N) →
  (D_N / (c_S * Real.log N / N) ≤ (C_W / c_S) * (Real.log N) ^ (k - 1)) ∧
  (D_N ≤ eps → c_S / eps ≤ N / Real.log N)) := by
  intro N D_N c_S C_W eps k hN hk hcS hCW heps hlo hhi
  have hN0 : 0 < N := by linarith
  have he3 : Real.exp 1 < 3 := by
    first
      | exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      | exact Real.exp_one_lt_three
  have hL1 : 1 < Real.log N := (Real.lt_log_iff_exp_lt hN0).mpr (by linarith)
  have hL0 : 0 < Real.log N := by linarith
  have hden : 0 < c_S * Real.log N / N := by positivity
  have n1 := hcS.ne'
  have n2 := hN0.ne'
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hden]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have e : C_W / c_S * Real.log N ^ j * (c_S * Real.log N / N) = C_W * Real.log N ^ (j + 1) / N := by
      field_simp <;> ring
    rw [e]
    exact hhi
  · intro hD
    have h1 : c_S * Real.log N / N ≤ eps := le_trans hlo hD
    rw [div_le_iff₀ hN0] at h1
    rw [div_le_div_iff₀ heps hL0]
    linarith [mul_comm N eps]
