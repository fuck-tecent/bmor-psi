import Conjectures.EmberEdisonNumberTheory.FiniteBinaryGoldbachMiddle.IntervalSplice
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes
import Conjectures.Goldbach.FiniteStandard4e18RolledTail

/-
SPDX-License-Identifier: Apache-2.0
Interval splice adapted from Ember Edison’s SmallEvenFromElliott.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/Helfgott2013CompleteTernaryGoldbachAndFourPrimes/Finite.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.FiniteBinaryGoldbachMiddle :
    ((∀ n : ℕ, 4 ≤ n → n ≤ 4000000000000000000 → Even n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ↔
    (∀ n : ℕ, 625000000001 ≤ n → n ≤ 3999999999857269825 → Even n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)) := by
  constructor
  · intro h n hlo hhi he
    exact h n (by omega) (by omega) he
  · intro hm
    have hp : EmberEdison.Adapter.EvenGoldbachRange 4 625000000000 := by
      intro n hlo hhi he
      exact ExactBinary.binary_all n he hlo hhi
    have ht : EmberEdison.Adapter.EvenGoldbachRange
        3999999999857269826 4000000000000000000 := Conjectures.Goldbach.FiniteStandard4e18RolledTail
    exact EmberEdison.Adapter.evenGoldbachRange_join (by decide)
      (EmberEdison.Adapter.evenGoldbachRange_join (by decide) hp hm) ht
