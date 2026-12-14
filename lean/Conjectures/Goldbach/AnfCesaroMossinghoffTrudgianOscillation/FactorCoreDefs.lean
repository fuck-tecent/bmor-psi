import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedMul

/-!
# Reusing fixed-point data for composite arguments

A zero table entry requests a direct evaluation. Otherwise the table supplies
a divisor whose own evaluation is direct. Each recursive call divides the
current argument by at least two.
-/

namespace CesOsc.Fixed

/-- Expose a numeral at the argument of a shared table lookup. -/
def canon {α : Type} (A : ℕ → α) (j : ℕ) : α :=
  Nat.casesOn j (A 0) (fun i => A (Nat.succ i))

theorem canon_eq {α : Type} (A : ℕ → α) (j : ℕ) : canon A j = A j := by
  cases j <;> rfl

/-- A factorization table with direct evaluation of its left factors. -/
def ValidFactors (D : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ n → D j = 0 ∨ 2 ≤ D j ∧ D j ∣ j ∧ D (D j) = 0

/-- Use at most the given number of fixed-point products. -/
def factorLoop (k : ℕ) (D : ℕ → ℕ) (A : ℕ → Pair) : ℕ → ℕ → Pair
  | 0, j => canon A j
  | d + 1, j =>
    Nat.casesOn (D j) (canon A j) (fun _ =>
      cmul k (S k) (canon A (D j)) (factorLoop k D A d (Nat.div j (D j))))

end CesOsc.Fixed
