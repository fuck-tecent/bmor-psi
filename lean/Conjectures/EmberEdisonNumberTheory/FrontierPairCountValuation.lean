import Conjectures.EmberEdisonNumberTheory.BinaryQuadraticPairCount

/-
SPDX-License-Identifier: Apache-2.0
Adapts the pair-count valuation from Goldbach Frontier.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/HEAD/lean/Goldbach/ParityTowerExt.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierPairCountValuation :
    (let rho : ℕ → ℕ := fun n =>
      (((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
        (fun xy : ℕ × ℕ => xy.1 % 2 = 1 ∧ xy.2 % 2 = 1 ∧ xy.2 ^ 2 + 2 * xy.1 ^ 2 = n)).card
    let A : ℕ → ℕ := fun N =>
      ((Finset.range N).filter (fun a => a % 16 = 3)).sum (fun a => rho a * rho (N - a))
    ∀ M : ℕ, M % 8 = 7 →
      padicValNat 2 (A (2 * M)) + 3 = padicValNat 2 (ArithmeticFunction.sigma 1 M)) := by
  intro rho A M hM
  have hcount := (Conjectures.EmberEdisonNumberTheory.BinaryQuadraticPairCount (2 * M) (by omega)).1
  change 8 * A (2 * M) = ArithmeticFunction.sigma 1 (2 * M / 2) at hcount
  rw [show 2 * M / 2 = M by omega] at hcount
  have hpos := ArithmeticFunction.sigma_pos 1 M (by omega)
  have hne : A (2 * M) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hcount
    omega
  rw [← hcount, EmberEdison.FrontierParity.padicValNat_eight_mul hne,
    Nat.add_comm (padicValNat 2 (A (2 * M))) 3]
