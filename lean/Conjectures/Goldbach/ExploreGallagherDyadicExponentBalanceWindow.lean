import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreGallagherDyadicExponentBalanceWindow : (letI := Classical.propDecidable;
∀ (X α β γ : ℝ), 16 ≤ X → 0 ≤ α → 0 ≤ β → 0 ≤ γ →
  (((X ^ β) ^ (2 : ℕ)) * (X ^ γ) = X ^ (2 * β + γ)) ∧
  ((((X ^ β) ^ (2 : ℕ)) * (X ^ γ) ≤ X ^ α) ↔ 2 * β + γ ≤ α) ∧
  (2 * β + γ ≤ α → X ^ α + ((X ^ β) ^ (2 : ℕ)) * (X ^ γ) ≤ 2 * (X ^ α))) := by
  intro X α β γ hX hα hβ hγ
  have hpos : 0 < X := by linarith
  have hlarge : 1 < X := by linarith
  have hid : ((X ^ β) ^ (2 : ℕ)) * X ^ γ = X ^ (2 * β + γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    exact Real.rpow_le_rpow_left_iff hlarge
  · intro h
    have hh : ((X ^ β) ^ (2 : ℕ)) * X ^ γ ≤ X ^ α := by
      rw [hid]
      exact (Real.rpow_le_rpow_left_iff hlarge).2 h
    linarith
