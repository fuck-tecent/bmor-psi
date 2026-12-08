import Mathlib
import Conjectures.Goldbach.LiLiuMissErhSplitPairCubicIndicator

private theorem sum_cubic_indicator (P : Finset ℕ) (r : ℕ → ℕ) (W : ℕ → ℝ)
    (h : ∀ p ∈ P, (if r p = 3 then (1 : ℝ) else 0) =
      (1 + 2 * ((r p : ℝ) - 1) + (jacobiSym (p : ℤ) 229 : ℝ)) / 6) :
    6 * (∑ p ∈ P.filter (fun p => r p = 3), W p) =
      (∑ p ∈ P, W p) + 2 * (∑ p ∈ P, ((r p : ℝ) - 1) * W p) +
      ∑ p ∈ P, (jacobiSym (p : ℤ) 229 : ℝ) * W p := by
  classical
  simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  calc
    6 * (if r p = 3 then W p else 0) =
        6 * ((if r p = 3 then (1 : ℝ) else 0) * W p) := by
          by_cases hr : r p = 3 <;> simp [hr]
    _ = W p + 2 * (((r p : ℝ) - 1) * W p) + (jacobiSym (p : ℤ) 229 : ℝ) * W p := by
          rw [h p hp]
          ring

theorem Conjectures.Goldbach.LiLiuSplitPairExactTwistBudget : (by
  classical
  exact
    let rootCount : ℕ → ℕ := fun p =>
      ((Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)).card

    let theta := fun p : ℕ => if p.Prime then Real.log p else 0
    ∀ (N : ℕ) (f : ℝ → ℝ),
      let P := (Finset.Ico 1 N).filter (fun p => p.Prime ∧ Nat.Coprime p N ∧ p ≠ 229)
      let W := fun p : ℕ => f ((p : ℝ)/N)^2 * theta p * theta (N-p)
      6*(∑ p ∈ P.filter (fun p => rootCount p = 3), W p) =
        (∑ p ∈ P, W p) +
        2*(∑ p ∈ P, ((rootCount p : ℝ)-1)*W p) +
        (∑ p ∈ P, (jacobiSym (p : ℤ) 229 : ℝ)*W p)) := by
  classical
  intro rootCount theta N f P W
  apply sum_cubic_indicator P rootCount W
  intro p hp
  obtain ⟨hprime, _, h229⟩ := (Finset.mem_filter.mp hp).2
  exact (Conjectures.Goldbach.LiLiuMissErhSplitPairCubicIndicator.2 p hprime h229).2
