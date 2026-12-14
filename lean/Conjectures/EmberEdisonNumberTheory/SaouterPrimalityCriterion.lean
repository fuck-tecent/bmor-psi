import Conjectures.EmberEdisonNumberTheory.SaouterPrimalityCriterion.GoldbachLean.Saouter1998.Theorem2

/-
SPDX-License-Identifier: Apache-2.0
Original contributions by Elliot Glazer and contributors.
https://github.com/elliotglazer/ternary-goldbach
-/

theorem Conjectures.EmberEdisonNumberTheory.SaouterPrimalityCriterion :
    (∀ (R : ℕ), R % 2 = 1 → 2 ^ 22 * R + 1 < 2 * (2 ^ 22) ^ 3 →
      (5 : ZMod (2 ^ 22 * R + 1)) ^ (2 ^ 22 * R / 2) = -1 →
      ((2 ^ 22 * R + 1).Prime ↔
        (R / (2 * 2 ^ 22) = 0 ∨
          ¬ IsSquare ((R % (2 * 2 ^ 22) : ℤ) ^ 2 - 8 * (R / (2 * 2 ^ 22) : ℤ))))) := by
  intro R hOdd hSize hPower
  exact ⟨GoldbachLean.Saouter1998.Thm2.theorem2_only_if R,
    GoldbachLean.Saouter1998.Thm2.theorem2_if R hOdd hSize hPower⟩
