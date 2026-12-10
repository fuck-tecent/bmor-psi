import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.EulerId

/-!
# Type I part: the main-term block (Steps 4 and 5 of Proposition I.8.3 at the shift)

`Bp z U n` is the sum `B(v)` of Step 4, formed with all pairs `(d, ℓ)` (the pairs with
`(d, ℓ) > 1` are kept, see scratch/KST1/notes.md).  The block `B5Stmt` says
`V_a B(v) = S_a(N) + O(L^(-A))` uniformly in `v ≤ x` and in the multipliers `a` whose prime
factors lie in `(|N|, z]`.  It is the shifted form of `TIMain` of KcOmegaSatheTarget
(Lemma I.8.4 with `x` in the place of `N` in its ranges, and `E_z` in the place of `E`).
-/

namespace KcShiftP71.TypeI

open Finset

/-- `B(v)` of Step 4 (with `U₀ = V₀ = U`). -/
noncomputable def Bp (z U : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 (Nat.floor U), nuz z d / (d.totient : ℝ) *
      (Real.log (n : ℝ) - Real.log (d : ℝ)) -
    ∑ d ∈ Icc 1 (Nat.floor U), ∑ ℓ ∈ Icc 1 (Nat.floor U),
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) /
        ((d * ℓ).totient : ℝ)

/-- The main-term block: `V_a B(v) = S_a(N) + O(L^(-A))`. -/
def B5Stmt : Prop :=
  ∀ ζ' : ℝ, 0 < ζ' → ζ' < 1 → ∀ A : ℝ, 0 < A → ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ a : ℕ, 1 ≤ a → Nat.Coprime a N.natAbs →
    (∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (Real.log x ^ ζ')) →
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x →
    |VaZ (Real.exp (Real.log x ^ ζ')) N a *
        Bp (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) n - Sa N a| ≤
      C * Real.log x ^ (-A)

end KcShiftP71.TypeI
