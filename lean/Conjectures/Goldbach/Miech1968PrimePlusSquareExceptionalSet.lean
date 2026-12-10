import Conjectures.Goldbach.Miech1968PrimePlusSquareExceptionalSet.Tiling
import Main
import Mathlib

theorem Conjectures.Goldbach.Miech1968PrimePlusSquareExceptionalSet : (letI := Classical.propDecidable;
∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 3 ≤ N →
      (((Finset.Icc 1 N).filter (fun n : ℕ =>
        ¬∃ p m : ℕ, Nat.Prime p ∧ p + m ^ 2 = n)).card : ℝ) ≤
        C * (N : ℝ) / ((Real.log (N : ℝ)) ^ A)) :=
  Conjectures.Goldbach.Miech1968.miech_main LFunction_eq_zero_re
