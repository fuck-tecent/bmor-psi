import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Interval splice adapted from Ember Edison’s SmallEvenFromElliott.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/Helfgott2013CompleteTernaryGoldbachAndFourPrimes/Finite.lean
-/

namespace EmberEdison.Adapter

def EvenGoldbachRange (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, lo ≤ n → n ≤ hi → Even n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

theorem evenGoldbachRange_join {lo b c hi : ℕ} (hbc : c ≤ b + 1)
    (left : EvenGoldbachRange lo b) (right : EvenGoldbachRange c hi) :
    EvenGoldbachRange lo hi := by
  intro n hn hlo he
  by_cases h : n ≤ b
  · exact left n hn h he
  · exact right n (by omega) hlo he

end EmberEdison.Adapter
