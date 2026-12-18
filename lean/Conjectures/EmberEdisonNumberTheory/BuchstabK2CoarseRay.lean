import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseRay.CoarseCoverSoundness
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray

/-- The K2 coarse interval and ray give a Chen representation from `10 ^ 1600`. -/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseRay :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (1 / 2 : ℝ) < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0) →
    ∀ n : ℕ, 10 ^ 1600 ≤ n → Even n →
      ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ n = p + m ∧ ArithmeticFunction.cardFactors m ≤ 2 := by
  intro hGRH n hlo hEven
  rcases Nat.le_total n (10 ^ 25000) with hhi | hray
  · exact BuchstabSwitchingK2.FiniteSlabs.coarse_1e1600_to_1e25000_pure_grh hGRH n hlo hhi hEven
  · exact Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray hGRH n hray hEven
