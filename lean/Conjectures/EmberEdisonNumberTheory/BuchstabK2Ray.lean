import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.TailPureGRH.EastTrackClosure

/-
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/TailPureGRH/EastTrackClosure.lean#L13-L18
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray :
    ((∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    (1 / 2 : ℝ) < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0) →
∀ n : ℕ, 10 ^ 25000 ≤ n → Even n →
  ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ n = p + m ∧ ArithmeticFunction.cardFactors m ≤ 2) := by
  exact BuchstabSwitchingK2.TailPureGRH.chen_above_1e25000_pure_grh
