import Mathlib
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Rectangles
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Large
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Conclusion

theorem Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes : (letI := Classical.propDecidable;
∀ (η : ℝ), 0 < η → η < (1 : ℝ) / 24 →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (p X : ℕ) (h : ℤ),
      Nat.Prime p → 3 ≤ p → Nat.Coprime h.natAbs p →
      1 ≤ X → X ≤ p →
      |∑ n ∈ Finset.Icc 1 X,
          ArithmeticFunction.vonMangoldt n *
            ((jacobiSym ((n : ℤ) * ((n : ℤ) + h)) p : ℤ) : ℝ)| ≤
        C * (X : ℝ) * ((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) *
          ((p : ℝ) ^ (-(η / 2)))) := by
  apply Fkm2014.finish
  intro δ hδ
  obtain ⟨W,hW,hr⟩ := Fkm2014.rectangles δ hδ
  obtain ⟨D,hD,hb⟩ := Fkm2014.block_budget_of δ hδ hW hr
  exact Fkm2014.large_of_bounds δ D hδ hD
    (fun _ _ hp3 a ha m T hT => Fkm2014.weight_prefix_bound hp3 a ha m T hT) hb
