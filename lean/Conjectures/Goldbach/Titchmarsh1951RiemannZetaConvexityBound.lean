import Mathlib
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaPoleAndBounds

theorem Conjectures.Goldbach.Titchmarsh1951RiemannZetaConvexityBound : (letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧
    ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 → 1 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * ((|t| + 2) ^ (((1 - σ) / 2) + ε))) := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_critical_strip_le hε
  exact ⟨C, hC, fun σ t hσ0 hσ1 ht => hbound ⟨hσ0, hσ1⟩ ht⟩
