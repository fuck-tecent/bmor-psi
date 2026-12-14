import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.CircleMethodAssembly

theorem Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem : (by
  classical
  let H : ℕ := 56250000
  exact
    ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℕ, 2 ≤ X₀ ∧
        ∀ X : ℕ, X₀ ≤ X →
          (((Finset.Icc 2 X).filter (fun n =>
            ¬ ∃ p p' : ℕ, p.Prime ∧ p'.Prime ∧ p < p' ∧ p' ≤ 2 * n ∧ p' - p ≤ H ∧
              (∃ q : ℕ, q.Prime ∧ (|(2 * (n : ℤ) - (p : ℤ) - (q : ℤ))| ≤ (H : ℤ))) ∧
              (∃ q' : ℕ, q'.Prime ∧ (|(2 * (n : ℤ) - (p' : ℤ) - (q' : ℤ))| ≤ (H : ℤ))))).card : ℝ) ≤
            ε * (X : ℝ)) := by
  exact AkenoGap.akeno_main_of_grh (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
