import Mathlib


theorem Conjectures.Goldbach.SynthB49DeligneHeckeSatakeNormalizedBound : (letI := Classical.propDecidable;
∀ (p : ℕ) (tau_p : ℝ),
  Nat.Prime p → |tau_p| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) →
  let lam : ℝ := tau_p / (p : ℝ) ^ ((11 : ℝ) / 2);
  let lam2 : ℝ := lam ^ 2 - 1;
  (|lam| ≤ 2) ∧ (lam ^ 2 ≤ 4) ∧ (-1 ≤ lam2) ∧ (lam2 ≤ 3) ∧ (|lam2| ≤ 3)) := by
  intro p tau_p hp h lam lam2
  have hP : 0 < (p : ℝ) ^ ((11 : ℝ) / 2) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have h1 : |tau_p / (p : ℝ) ^ ((11 : ℝ) / 2)| ≤ 2 := by
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
    exact h
  have key : ∀ q : ℝ, |q| ≤ 2 → |q| ≤ 2 ∧ q ^ 2 ≤ 4 ∧ -1 ≤ q ^ 2 - 1 ∧ q ^ 2 - 1 ≤ 3 ∧ |q ^ 2 - 1| ≤ 3 := by
    intro q hq
    have h2 := abs_le.mp hq
    refine ⟨hq, by nlinarith, by nlinarith [sq_nonneg q], by nlinarith, ?_⟩
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg q]
  exact key _ h1
