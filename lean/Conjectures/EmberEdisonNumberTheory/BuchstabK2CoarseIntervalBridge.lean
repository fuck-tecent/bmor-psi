import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.CoarseEndpointBridges

/-
Interval bridge for Buchstab Switching version 3, coarse slab.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/CoarseLinearBridge.lean#L591-L598
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge :
    ((∀ N : ℕ, (3684 : ℝ) ≤ Real.log (N : ℝ) → N ≤ 10 ^ 25000 → Even N →
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ ArithmeticFunction.cardFactors m ≤ 2) →
∀ N : ℕ, 10 ^ 1600 ≤ N → N ≤ 10 ^ 25000 → Even N →
  ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ ArithmeticFunction.cardFactors m ≤ 2) := by
  intro h N hlo hhi hEven
  exact h N (BuchstabSwitchingK2.FiniteSlabs.log_ge_3684_of_ge_1e1600 hlo) hhi hEven
