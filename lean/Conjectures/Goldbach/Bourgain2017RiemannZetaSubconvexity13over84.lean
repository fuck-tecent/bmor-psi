import Mathlib
import Main
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis

theorem Conjectures.Goldbach.Bourgain2017RiemannZetaSubconvexity13over84 : (letI := Classical.propDecidable;
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ, 2 ≤ t →
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * t ^ (((13 : ℝ) / 84) + ε)) := by
  intro ε hε
  have h := AnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_implies_lindelof
    (AnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr riemannHypothesis)
  obtain ⟨C, hC, hb⟩ := h ε hε
  refine ⟨C * (2 : ℝ)^ε, by positivity, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := by linarith
  calc
    _ ≤ C * (|t| + 2)^ε := hb t
    _ ≤ C * (2*t)^ε := by
      rw [abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hε.le) hC.le
    _ = (C * (2 : ℝ)^ε) * t^ε := by rw [Real.mul_rpow (by norm_num) ht0, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith : ε ≤ 13 / 84 + ε)) (by positivity)
