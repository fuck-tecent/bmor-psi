import Mathlib
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs

/-!
Shared definitions for Theorem 1.11 (Karalis--Cleveland v4): shifts up to `x ^ θ`.
The regular-shift engine is the verified module `KcShiftCor132SumOverMultipliersRegular`.
-/

namespace KcT111

/-- The scales `lam j = 7 ^ (j - 1) * B * log log x`, so that `exp (lam (i + 1)) = (log x) ^ (7 ^ i * B)`. -/
noncomputable def lam (B x : ℝ) (j : ℕ) : ℝ := (7 : ℝ) ^ (j - 1) * B * Real.log (Real.log x)

/-- The multiplier predicate of the frozen statement. -/
def mult (k : ℕ) (B x : ℝ) (a : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i

/-- The weighted pair count of the frozen statement. -/
noncomputable def Rw (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0

end KcT111
