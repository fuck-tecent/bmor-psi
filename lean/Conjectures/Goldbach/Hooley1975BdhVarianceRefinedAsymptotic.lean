import Mathlib
import Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptotic.SqfreeSums
import Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptotic.FractionalHelpers
import Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptotic.MainTermRefined
import Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptotic.VarReduction

open Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptoticAux

theorem Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptotic : (letI := Classical.propDecidable;
∃ (c : ℝ),
  ∀ (A : ℝ), 0 < A →
    ∃ (C : ℝ), 0 < C ∧
      ∀ (X Q : ℕ), 3 ≤ X → 1 ≤ Q → Q ≤ X →
        |(∑ q ∈ Finset.Icc 1 Q,
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
              ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n % q = a % q),
                  ArithmeticFunction.vonMangoldt n) -
                (X : ℝ) / (Nat.totient q : ℝ)) ^ 2) -
          ((Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ) - c * (Q : ℝ) * (X : ℝ))| ≤
          C * (((Q : ℝ) ^ ((5 : ℝ) / 4)) * ((X : ℝ) ^ ((3 : ℝ) / 4)) +
               ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)))) := by
  refine ⟨1 + (2 + sqfreeConst - fracIntConst), ?_⟩
  intro A hA
  obtain ⟨C, hC, hBound⟩ :=
    hooley_of_Mdiv_asymp (2 + sqfreeConst - fracIntConst) Mdiv_sub_square_asymp A hA
  refine ⟨C, hC, fun X Q hX hQ hQX => ?_⟩
  have hB := hBound X Q hX hQ hQX
  convert hB using 3
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
  congr 2
  exact Finset.sum_congr (by ext n; simp) fun _ _ => rfl
