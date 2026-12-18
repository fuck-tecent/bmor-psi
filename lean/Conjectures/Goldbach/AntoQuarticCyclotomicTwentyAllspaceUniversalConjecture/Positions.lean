import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Base
import Mathlib.Tactic.FinCases

/- Adapted from the conductor-15 Positions proof in the Goldbach community
   development based on @zhengjieji, Seven (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

namespace Twenty
noncomputable section

variable {R : Type*} [CommRing R]

/-- For the real period c, the element c² - 2 satisfies x² - x - 1 = 0. -/
def positions (c : R) : Fin 4 → R := ![0, 1, c^2 - 2, c^2 - 1]

theorem positions_units (c : R) (hc : c^4 - 5*c^2 + 5 = 0) :
    ∀ i j : Fin 4, i ≠ j → IsUnit (positions c j - positions c i) := by
  have h₁ : IsUnit (c^2 - 1) := by
    rw [isUnit_iff_dvd_one]
    refine ⟨4 - c^2, ?_⟩
    linear_combination hc
  have h₂ : IsUnit (c^2 - 2) := by
    rw [isUnit_iff_dvd_one]
    refine ⟨c^2 - 3, ?_⟩
    linear_combination -hc
  have h₃ : IsUnit (c^2 - 3) := by
    rw [isUnit_iff_dvd_one]
    refine ⟨c^2 - 2, ?_⟩
    linear_combination -hc
  have h₄ : ∀ i j : Fin 4, i < j → IsUnit (positions c j - positions c i) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals simp only [positions, Matrix.cons_val_zero', Matrix.cons_val_succ', sub_zero]
    · exact isUnit_one
    · exact h₂
    · exact h₁
    · convert h₃ using 1
      ring
    · convert h₂ using 1
      ring
    · convert (isUnit_one : IsUnit (1 : R)) using 1
      ring
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact h₄ i j h
  · rw [← neg_sub]
    exact (h₄ j i h).neg

end
end Twenty
