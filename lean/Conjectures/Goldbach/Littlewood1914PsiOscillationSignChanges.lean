import Mathlib
import Main
import Conjectures.Goldbach.Littlewood1914PsiOscillationSignChanges.Proof

theorem Conjectures.Goldbach.Littlewood1914PsiOscillationSignChanges :
    (letI := Classical.propDecidable;
    ∃ c : ℝ, 0 < c ∧
      ∀ X : ℕ, 16 ≤ X →
        (∃ N1 : ℕ, X ≤ N1 ∧
          c * Real.sqrt (N1 : ℝ) * Real.log (Real.log (Real.log (N1 : ℝ))) ≤
            (Finset.sum (Finset.Icc 1 N1) (fun n => ArithmeticFunction.vonMangoldt n)) - (N1 : ℝ)) ∧
        (∃ N2 : ℕ, X ≤ N2 ∧
          (Finset.sum (Finset.Icc 1 N2) (fun n => ArithmeticFunction.vonMangoldt n)) - (N2 : ℝ) ≤
            -(c * Real.sqrt (N2 : ℝ) * Real.log (Real.log (Real.log (N2 : ℝ)))))) :=
  Conjectures.Goldbach.Littlewood1914PsiOscillationSignChanges.proof_from_grh
    LFunction_eq_zero_re
