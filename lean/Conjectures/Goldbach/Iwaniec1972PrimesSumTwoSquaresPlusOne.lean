import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Diagonal
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.FiniteDepth
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Remainder
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Rankin

theorem Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne :
letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, 4 ≤ N0 ∧
  ∀ N : ℕ, N0 ≤ N →
    c * (N : ℝ) / ((Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)) ≤
      (((Finset.Icc 2 N).filter (fun p : ℕ =>
        Nat.Prime p ∧ ∃ a b : ℕ, a ^ 2 + b ^ 2 + 1 = p)).card : ℝ) :=
  IwaniecShift.of_diagonal_lower
    (IwaniecShift.diagonal_of_comparison IwaniecShift.finiteDepth IwaniecShift.remainder)
