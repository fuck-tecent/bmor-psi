import Mathlib
import Main
import Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e.LiftMain

theorem Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e : ¬ (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let R : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
    let D : ℕ → ℝ := fun m => Real.log ((m:ℝ)/(R m:ℝ))
    let T := S.filter fun x => Real.log L ≤ D (x*(N-x)+1)
    (T.card:ℝ) * Real.sqrt L ≤ M) := by
  exact LiftTail.refute LFunction_eq_zero_re
