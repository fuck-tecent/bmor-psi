import Mathlib

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/Setup.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Three candidates for a primitive root

Notation separating the prime sieve from the multiplicative argument.
For a prime in the sieve set, all three integers are nonsquares. There
is at most one odd prime divisor of p−1 below the larger threshold.
-/

noncomputable section
namespace HBFixedSieve
open Filter

def base (i : Fin 3) : ℕ := ![2, 3, 5] i

def hit (p : ℕ) : Prop :=
  orderOf (2 : ZMod p) = p - 1 ∨ orderOf (3 : ZMod p) = p - 1 ∨ orderOf (5 : ZMod p) = p - 1

def sizeOne (X : ℕ) (δ : ℝ) : ℝ := (X : ℝ) ^ ((1 : ℝ) / 2 - δ)
def sizeThree (X : ℕ) (δ : ℝ) : ℝ := (X : ℝ) ^ ((3 : ℝ) / 4 - δ)

def smallOne (X : ℕ) (δ : ℝ) (p : ℕ) : Prop :=
  ∃ i : Fin 3, (orderOf (base i : ZMod p) : ℝ) ≤ sizeOne X δ

def smallThree (X : ℕ) (δ : ℝ) (p : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ sizeThree X δ ∧ ∀ i : Fin 3, (base i : ZMod p) ^ d = 1

def split (X : ℕ) (δ : ℝ) (m : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 4 + δ) ≤ q ∧
    (m = q ∨ ∃ r : ℕ, r.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ r ∧ m = q * r)

def candidate (X : ℕ) (δ : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ 5 < p ∧ (p % 120 = 53 ∨ p % 120 = 77) ∧ split X δ ((p - 1) / 4)

open scoped Classical in
def sieveSet (X : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.Icc 2 X).filter (candidate X δ)

open scoped Classical in
def exception (X : ℕ) (P : ℕ → Prop) : Finset ℕ :=
  (Finset.Icc 2 X).filter (fun p => p.Prime ∧ 5 < p ∧ P p)

def mass (X : ℕ) : ℝ := (X : ℝ) / (Real.log (X : ℝ)) ^ 2

def Sieve : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/10 ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    c * mass X ≤ ((sieveSet X δ).card : ℝ)

theorem base_mem (i : Fin 3) : base i = 2 ∨ base i = 3 ∨ base i = 5 := by
  fin_cases i <;> simp [base]

theorem base_prime (i : Fin 3) : (base i).Prime := by
  rcases base_mem i with h|h|h <;> rw [h] <;> decide

theorem base_le (i : Fin 3) : base i ≤ 5 := by
  have := base_mem i
  omega

theorem base_ne_zero {p : ℕ} (hp5 : 5 < p) (i : Fin 3) :
    (base i : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  exact (lt_of_le_of_lt (base_le i) hp5).not_ge (Nat.le_of_dvd (base_prime i).pos hd)

end HBFixedSieve
