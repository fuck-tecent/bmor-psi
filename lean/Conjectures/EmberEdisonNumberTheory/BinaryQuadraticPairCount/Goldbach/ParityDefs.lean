import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the goldbach-frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ParityDefs (cached Goldbach.Parity sources).
Adapted for Goldbach Proofs.
-/

namespace EmberEdison.FrontierParity

open Finset

def rho (n : ℕ) : ℕ :=
  ((range (n + 1) ×ˢ range (n + 1)).filter
    (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.2 ^ 2 + 2 * p.1 ^ 2 = n)).card

def pairCount (N : ℕ) : ℕ :=
  ∑ a ∈ (range N).filter (fun a => a % 16 = 3), rho a * rho (N - a)

def W (n : ℕ) : ℕ :=
  ∑ q ∈ n.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3), padicValNat 2 (n.factorization q + 1)

def PrimePowSq (a : ℕ) : Prop :=
  ∃ q k m : ℕ, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 3) ∧ Nat.Coprime q m ∧ a = q ^ (4 * k + 1) * m ^ 2

def parity_pair_count : Prop :=
  ∀ N : ℕ, N % 16 = 14 → 8 * pairCount N = ArithmeticFunction.sigma 1 (N / 2)

def parity_two_shapes : Prop :=
  ∀ N : ℕ, N % 16 = 14 → padicValNat 2 (ArithmeticFunction.sigma 1 (N / 2)) = 3 →
    ∃ a b : ℕ, a + b = N ∧ a % 16 = 3 ∧ b % 16 = 11 ∧ PrimePowSq a ∧ PrimePowSq b

def parity_two_p : Prop :=
  ∀ p : ℕ, p.Prime → p % 16 = 7 →
    ∃ a b : ℕ, a + b = 2 * p ∧ a % 16 = 3 ∧ b % 16 = 11 ∧ PrimePowSq a ∧ PrimePowSq b

def parity_two_pq : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p % 8 = 5 → q % 8 = 3 →
    ∃ a b : ℕ, a + b = 2 * p * q ∧ a % 16 = 3 ∧ b % 16 = 11 ∧ PrimePowSq a ∧ PrimePowSq b

def parity_tower : Prop :=
  ∀ N : ℕ, N % 16 = 14 → ∃ a, a < N ∧ a % 16 = 3 ∧ 0 < rho a ∧ 0 < rho (N - a) ∧
    W a + W (N - a) + 1 ≤ padicValNat 2 (ArithmeticFunction.sigma 1 (N / 2))

example : rho 3 = 1 := by decide +kernel
example : rho 27 = 2 := by decide +kernel
example : pairCount 30 = 3 := by decide +kernel

end EmberEdison.FrontierParity
