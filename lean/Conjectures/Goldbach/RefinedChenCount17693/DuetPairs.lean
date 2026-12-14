import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCommon

/-!
# Ordered pairs of large primes for the switched term

SPDX-License-Identifier: Apache-2.0
Both orders are kept and the diagonal is allowed. The two bands are closed.
-/
noncomputable section
namespace DuetMass
open Finset
open scoped Classical

def pool (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 2 N) ×ˢ (Icc 2 N)).filter fun v =>
    v.1.Prime ∧ v.2.Prime ∧
    (N : ℝ)^(42987/100000:ℝ) ≤ v.1 ∧ (N : ℝ)^(42987/100000:ℝ) ≤ v.2 ∧ v.1*v.2 < N

def switched (N : ℕ) : Finset (ℕ × ℕ) :=
  (pool N).filter fun v => Nat.Prime (N - v.1*v.2)

def transition (N : ℕ) (r : ℕ) : Prop :=
  ((N : ℝ)^(4347/10000:ℝ) ≤ r ∧ (r : ℝ) ≤ (N : ℝ)^(4481/10000:ℝ)) ∨
  ((N : ℝ)^(5519/10000:ℝ) ≤ r ∧ (r : ℝ) ≤ (N : ℝ)^(5653/10000:ℝ))

def belt (N : ℕ) : Finset (ℕ × ℕ) :=
  (pool N).filter fun v => transition N v.2

end DuetMass
end
