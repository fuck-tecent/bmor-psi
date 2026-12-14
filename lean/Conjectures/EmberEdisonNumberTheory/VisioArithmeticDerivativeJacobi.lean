import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
import Conjectures.EmberEdisonNumberTheory.VisioArithmeticDerivativeJacobi.Upstream

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.VisioArithmeticDerivativeJacobi :
    (∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → (∀ p ∈ S, Odd p) →
    jacobiSym ((∑ p ∈ S, ∏ q ∈ S.erase p, q : ℕ) : ℤ) (∏ p ∈ S, p) =
      (-1 : ℤ) ^ Nat.choose (S.filter (fun p => p % 4 = 3)).card 2) := by
  exact SieveParity.lagarias_derivative_jacobi
