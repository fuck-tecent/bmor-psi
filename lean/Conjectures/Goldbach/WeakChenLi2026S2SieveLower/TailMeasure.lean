import Mathlib

/-! Closed interval bounds for the two measures used to charge long stopped prefixes. -/

open Finset
namespace Wang2.Tail

structure Measure (P : Finset ℕ) (x w : ℕ → ℝ) (Z : ℝ) : Prop where
  nn : ∀ p ∈ P, 0 ≤ w p
  cap : ∀ p ∈ P, x p ≤ Z
  weights : ∀ a b : ℝ, 0.01 ≤ a → a ≤ b → b ≤ 1 →
    (∑ p ∈ P with a ≤ x p ∧ x p ≤ b, w p) ≤ Real.log (b/a) + 1/10^10
  moment : ∀ a b : ℝ, 0.01 ≤ a → a ≤ b → b ≤ 1 →
    (∑ p ∈ P with a ≤ x p ∧ x p ≤ b, w p * x p) ≤ b - a + 1/10^10

end Wang2.Tail
