import Mathlib


theorem Conjectures.Goldbach.AntZsqrt3NoNormNegOneAndFundUnit : (by
  classical
  exact (∀ z : Zsqrtd 3, z.norm ≠ -1) ∧
    IsUnit (⟨2, 1⟩ : Zsqrtd 3) ∧
    (⟨2, 1⟩ : Zsqrtd 3).norm = 1 ∧
    0 < (⟨2, 1⟩ : Zsqrtd 3).re) := by
  refine ⟨fun z h => ?_, ?_, by decide, by decide⟩
  · rw [Zsqrtd.norm_def] at h
    have h' : z.re * z.re = 3 * (z.im * z.im) - 1 := by linarith
    have h3 : (z.re * z.re) % 3 = 2 := by omega
    have h4 := Int.mul_emod z.re z.re 3
    have h0 : z.re % 3 = 0 ∨ z.re % 3 = 1 ∨ z.re % 3 = 2 := by omega
    rcases h0 with h0 | h0 | h0 <;> rw [h0] at h4 <;> omega
  · exact Zsqrtd.norm_eq_one_iff.mp (by decide)
