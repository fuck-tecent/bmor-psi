import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.TriangleLogSaving.A03b : (∀ (a : ℕ → ℝ) (K : ℕ), a 1 = a (2^K) + ∑ i ∈ Finset.range K, (a (2^i) - a (2^(i+1)))) := by
  intro a K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    exact ih.trans (by ring)
