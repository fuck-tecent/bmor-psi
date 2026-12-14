import Mathlib.Data.Nat.Prime.Basic
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.AnfSparseTolevTernaryInequalityTheorem.Assembly

theorem Conjectures.Goldbach.AnfSparseTolevTernaryInequalityTheorem : (by
  classical
  exact
    ∀ c : ℝ, 1 < c → c < (15 : ℝ) / 14 →
      ∀ E : ℝ, 0 < E →
        ∃ η₀ : ℝ, 3 ≤ η₀ ∧
          ∀ η : ℝ, η₀ ≤ η →
            ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
              |(p₁ : ℝ) ^ c + (p₂ : ℝ) ^ c + (p₃ : ℝ) ^ c - η| < (Real.log η) ^ (-E)) := by
  exact TolevTernary.Assembly.tolev_of_grh_progression
    (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
