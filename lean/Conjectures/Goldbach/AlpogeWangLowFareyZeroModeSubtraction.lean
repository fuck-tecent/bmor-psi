import Mathlib
open MeasureTheory Set
theorem Conjectures.Goldbach.AlpogeWangLowFareyZeroModeSubtraction : (by
  classical
  exact
    ∀ (U : ℝ → ℝ) (L H : Set ℝ) (Z P rDiag rGcd rDen eDiag eGcd eDen eArc : ℝ),
      MeasurableSet L → MeasurableSet H → Disjoint L H →
      MeasureTheory.Integrable U → (∀ x, 0 ≤ U x) →
      (∫ x, U x) = Z + P + rDiag + rGcd + rDen →
      |rDiag| ≤ eDiag → |rGcd| ≤ eGcd → |rDen| ≤ eDen →
      |(∫ x in L, U x) - Z| ≤ eArc →
      0 ≤ (∫ x in H, U x) ∧
        (∫ x in H, U x) ≤ |P| + eDiag + eGcd + eDen + eArc) := by
  intro U L H Z P d g n ed eg en ea hL hH hd hU hpos hsum h1 h2 h3 h4
  refine ⟨integral_nonneg hpos, ?_⟩
  have hu := setIntegral_union hd hH hU.integrableOn hU.integrableOn
  have hle : (∫ x in L ∪ H, U x) ≤ ∫ x, U x := by
    simpa using (setIntegral_le_integral hU (Filter.Eventually.of_forall hpos) (s := L ∪ H))
  rw [hu, hsum] at hle
  linarith [le_abs_self P, le_abs_self d, le_abs_self g, le_abs_self n, (abs_le.mp h4).1]