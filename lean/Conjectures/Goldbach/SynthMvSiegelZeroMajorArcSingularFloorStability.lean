import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.SynthMvSiegelZeroMajorArcSingularFloorStability : (letI := Classical.propDecidable;
∀ (N : ℕ) (C₂ η S_exact S_Q M_mod : ℝ),
  16 ≤ N → 2 ∣ N → 0 < C₂ → 0 < η → η < 1 →
  2 * C₂ ≤ S_exact →
  |S_Q - S_exact| ≤ (η / 2) * C₂ →
  η * S_Q * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤ M_mod →
  ((3 : ℝ) / 2) * η * C₂ * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤ M_mod ∧
  0 < ((3 : ℝ) / 2) * η * C₂ * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by
  intro N C₂ η S_exact S_Q M_mod hN _ hC hη hη1 hS hE hM
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hden : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlog
  have hfloor : ((3 : ℝ) / 2) * C₂ ≤ S_Q := by
    have hlow := (abs_le.mp hE).1
    have hsmall := mul_lt_mul_of_pos_right hη1 hC
    nlinarith
  constructor
  · apply le_trans _ hM
    apply (div_le_div_iff_of_pos_right hden).2
    have hmul := mul_le_mul_of_nonneg_left hfloor (le_of_lt hη)
    have hmulN := mul_le_mul_of_nonneg_right hmul (le_of_lt hNp)
    nlinarith
  · positivity
