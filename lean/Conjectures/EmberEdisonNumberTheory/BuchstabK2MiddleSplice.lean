import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.FiniteBinaryGoldbachMiddle

/-
Interval splice for Buchstab Switching version 3.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2MiddleSplice :
    ((∀ n : ℕ, 625000000001 ≤ n → n ≤ 3999999999857269825 → Even n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) →
(∀ n : ℕ, 4 * 10 ^ 18 ≤ n → Even n → ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ n = p + m ∧ ArithmeticFunction.cardFactors m ≤ 2) →
∀ n : ℕ, 4 ≤ n → Even n →
  ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ n = p + m ∧ ArithmeticFunction.cardFactors m ≤ 2) := by
  intro middle high n hn he
  by_cases highRange : 4 * 10 ^ 18 ≤ n
  · exact high n highRange he
  · have lowRange : n ≤ 4000000000000000000 := by
      norm_num at highRange ⊢
      omega
    obtain ⟨p, q, hp, hq, hpq⟩ := Conjectures.EmberEdisonNumberTheory.FiniteBinaryGoldbachMiddle.mpr middle n hn lowRange he
    refine ⟨p, q, hp, hq.one_lt, hpq.symm, ?_⟩
    rw [ArithmeticFunction.cardFactors_apply_prime hq]
    decide
