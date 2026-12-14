import Conjectures.EmberEdisonNumberTheory.SaouterPrimalityCriterion

/-
SPDX-License-Identifier: Apache-2.0
Uses Elliot Glazer’s formalization of the Saouter criterion.
https://github.com/elliotglazer/ternary-goldbach
-/

theorem Conjectures.EmberEdisonNumberTheory.SaouterSmallOddMultiplier :
    (∀ R : ℕ, R % 2 = 1 → R < 2 * 2 ^ 22 →
      (5 : ZMod (2 ^ 22 * R + 1)) ^ (2 ^ 22 * R / 2) = -1 →
      (2 ^ 22 * R + 1).Prime) := by
  intro R hodd hR hpow
  have hsize : 2 ^ 22 * R + 1 < 2 * (2 ^ 22) ^ 3 := by omega
  exact (Conjectures.EmberEdisonNumberTheory.SaouterPrimalityCriterion R hodd hsize hpow).mpr
    (Or.inl (Nat.div_eq_of_lt hR))
