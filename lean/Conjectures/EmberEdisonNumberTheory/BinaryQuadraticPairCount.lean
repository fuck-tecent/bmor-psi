import Conjectures.EmberEdisonNumberTheory.BinaryQuadraticPairCount.Goldbach.Parity

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the goldbach-frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.BinaryQuadraticPairCount :
    (let rho : ℕ → ℕ := fun n =>
      (((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
        (fun xy : ℕ × ℕ => xy.1 % 2 = 1 ∧ xy.2 % 2 = 1 ∧ xy.2 ^ 2 + 2 * xy.1 ^ 2 = n)).card;
    let shape : ℕ → Prop := fun a =>
      ∃ q k m : ℕ, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 3) ∧
        Nat.Coprime q m ∧ a = q ^ (4 * k + 1) * m ^ 2;
    let W : ℕ → ℕ := fun n =>
      (n.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3)).sum
        (fun q => padicValNat 2 (n.factorization q + 1));
    ∀ N : ℕ, N % 16 = 14 →
      (8 * ((Finset.range N).filter (fun a => a % 16 = 3)).sum
        (fun a => rho a * rho (N - a)) = ArithmeticFunction.sigma 1 (N / 2)) ∧
      (padicValNat 2 (ArithmeticFunction.sigma 1 (N / 2)) = 3 →
        ∃ a b : ℕ, a + b = N ∧ a % 16 = 3 ∧ b % 16 = 11 ∧ shape a ∧ shape b) ∧
      (∃ a : ℕ, a < N ∧ a % 16 = 3 ∧ 0 < rho a ∧ 0 < rho (N - a) ∧
        W a + W (N - a) + 1 ≤ padicValNat 2 (ArithmeticFunction.sigma 1 (N / 2)))) := by
  dsimp only
  intro N hN
  exact ⟨EmberEdison.FrontierParity.parity_pair_count_of N hN,
    EmberEdison.FrontierParity.parity_two_shapes_of N hN,
    EmberEdison.FrontierParity.parity_tower_of N hN⟩
