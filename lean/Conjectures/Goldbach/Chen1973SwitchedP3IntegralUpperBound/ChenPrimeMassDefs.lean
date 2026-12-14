import Mathlib

open Finset

namespace ChenP3Mass

noncomputable def strictPairs (T : ℕ) (z : ℝ) : Finset (ℕ × ℕ) :=
  ((Icc 2 T) ×ˢ (Icc 2 T)).filter fun p =>
    p.1.Prime ∧ p.2.Prime ∧ z ≤ p.1 ∧ p.1 < p.2 ∧ p.1 * p.2 ≤ T

end ChenP3Mass
