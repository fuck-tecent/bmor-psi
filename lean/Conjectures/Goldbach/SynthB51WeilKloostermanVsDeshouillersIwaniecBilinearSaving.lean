import Mathlib

theorem Conjectures.Goldbach.SynthB51WeilKloostermanVsDeshouillersIwaniecBilinearSaving : (letI := Classical.propDecidable;
∀ (C_DI c M N : ℝ),
  0 < C_DI → 1 ≤ c → 0 < M → 0 < N →
  c ≤ Real.sqrt (M * N) → 2 * C_DI < Real.sqrt c →
  let W : ℝ := M * N * Real.sqrt c
  let D : ℝ := C_DI * (c + Real.sqrt (M * N)) * Real.sqrt (M * N)
  0 < D ∧ D ≤ 2 * C_DI * (M * N) ∧ D < W ∧ Real.sqrt c / (2 * C_DI) ≤ W / D) := by
  intro C c M N hC hc hM hN hcs hCc
  dsimp only
  have hMN : 0 < M * N := mul_pos hM hN
  have hs : 0 < Real.sqrt (M * N) := Real.sqrt_pos.mpr hMN
  have hss : Real.sqrt (M * N) * Real.sqrt (M * N) = M * N := Real.mul_self_sqrt hMN.le
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr (by linarith)
  generalize Real.sqrt (M * N) = s at hs hss hcs ⊢
  generalize Real.sqrt c = r at hsc hCc ⊢
  have hD : 0 < C * (c + s) * s := mul_pos (mul_pos hC (by linarith)) hs
  have e : 2 * C * (M * N) - C * (c + s) * s = C * s * (s - c) := by
    rw [← hss]; ring
  have hnn : 0 ≤ C * s * (s - c) := mul_nonneg (mul_nonneg hC.le hs.le) (sub_nonneg.mpr hcs)
  have hD2 : C * (c + s) * s ≤ 2 * C * (M * N) := by linarith
  have hlt : 2 * C * (M * N) < r * (M * N) := mul_lt_mul_of_pos_right hCc hMN
  have hrD : r * (C * (c + s) * s) ≤ r * (2 * C * (M * N)) :=
    mul_le_mul_of_nonneg_left hD2 hsc.le
  refine ⟨hD, hD2, by linarith, ?_⟩
  have h2C : 0 < 2 * C := by linarith
  rw [div_le_div_iff₀ h2C hD]
  nlinarith [hrD]
