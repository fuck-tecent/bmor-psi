import Mathlib

theorem Conjectures.Goldbach.SynthB53BdgVinogradovKKplus1VsHua2PowKCrossover : (letI := Classical.propDecidable;
∀ (k : ℕ),
  (1 ≤ k → k ≤ 4 → 2 ^ k ≤ k * (k + 1)) ∧
  (5 * (5 + 1) < 2 ^ 5) ∧
  (5 ≤ k → k * (k + 1) < 2 ^ k)) := by
  intro k
  refine ⟨?_, by decide, ?_⟩
  · intro h₁ h₄
    interval_cases k <;> decide
  · induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro h
      by_cases hk : 5 ≤ k
      · have hp := ih hk
        rw [pow_succ]
        nlinarith [Nat.mul_le_mul_left (k + 1) (show k + 2 ≤ k + k by omega)]
      · have he : k = 4 := by omega
        subst k
        decide
