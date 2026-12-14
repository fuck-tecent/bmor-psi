import Mathlib

theorem Conjectures.Goldbach.SynthBdgWooleyCriticalExponentDiagonalVsNondiagonal : (by
  classical
  exact ∀ (k : ℕ) (X s : ℝ), 1 ≤ k → 2 ≤ X → 0 < s →
    let c := ((k : ℝ) * ((k : ℝ) + 1)) / 2
    (s ≤ 2 * s - c ↔ c ≤ s) ∧ (s = c → X ^ s + X ^ (2 * s - c) = 2 * X ^ c) ∧
      (s ≤ c → X ^ s + X ^ (2 * s - c) ≤ 2 * X ^ s)) := by
  intro k X s hk hX hs
  set c : ℝ := ((k : ℝ) * ((k : ℝ) + 1)) / 2
  have hX1 : (1 : ℝ) ≤ X := by linarith
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro hsc
    have h1 : 2 * s - c = s := by rw [hsc]; ring
    have h2 : c = s := hsc.symm
    rw [h1, h2]
    exact (two_mul (X ^ s)).symm
  · intro hsc
    have h1 : 2 * s - c ≤ s := by linarith
    have h2 : X ^ (2 * s - c) ≤ X ^ s := Real.rpow_le_rpow_of_exponent_le hX1 h1
    linarith
