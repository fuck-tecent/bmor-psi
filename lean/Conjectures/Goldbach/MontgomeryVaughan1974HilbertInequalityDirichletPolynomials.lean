import Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials.Weighted
open MeasureTheory Set Finset GoldbachMV74 AnalyticNumberTheory.AnalyticTools
theorem Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ T : ℝ, 0 < T →
    ∀ N : ℕ, 1 ≤ N →
      ∀ a : ℕ → ℂ,
        |MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) T))
            (fun t : ℝ =>
              ‖Finset.sum (Finset.Icc 1 N)
                (fun n : ℕ => a n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I)))‖ ^ 2) -
          T * Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ‖a n‖ ^ 2)| ≤
          C * Finset.sum (Finset.Icc 1 N) (fun n : ℕ => (n : ℝ) * ‖a n‖ ^ 2)) := by
  refine ⟨4*weightedHilbertConstant,mul_pos (by norm_num) weightedHilbertConstant_pos,?_⟩
  intro T hT N _ a
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT.le]
  simpa only [dirichletPoly,Complex.ofReal_zero,zero_add,sub_zero,mul_zero,Real.rpow_zero,
    mul_one,neg_mul] using weighted_dirichletPoly_mean_square a N 0 0 T
