import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryTaskAnalytic
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.FixedRadiusDoubleCover
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.FixedRadiusTernaryCoverClasses

open Goldbach.IsolatedLoggap in
theorem Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen : (by
  classical
  exact
    ∀ K : ℝ, 0 < K →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
            2 * n + 1 = p₁ + p₂ + p₃ ∧
            (∀ q : ℕ, q.Prime → q ≠ p₁ → K * Real.log (p₁ : ℝ) < |(q : ℝ) - (p₁ : ℝ)|) ∧
            (∀ q : ℕ, q.Prime → q ≠ p₂ → K * Real.log (p₂ : ℝ) < |(q : ℝ) - (p₂ : ℝ)|) ∧
            (∀ q : ℕ, q.Prime → q ≠ p₃ → K * Real.log (p₃ : ℝ) < |(q : ℝ) - (p₃ : ℝ)|)) := by
  exact isolated_loggap_ternary_of_uniformTaskCountLower (by norm_num) (by norm_num)
    uniform_ternary_task_count (fun _ hK => eventually_ternary_cover_classes_of_fixed_radius
      hK (by norm_num) (fun A _ => eventually_fixed_radius_double_cover A))
