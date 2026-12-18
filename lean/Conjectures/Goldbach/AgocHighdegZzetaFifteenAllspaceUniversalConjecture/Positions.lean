import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Units
import Mathlib.Tactic.FinCases

namespace Fifteen
noncomputable section

variable {R : Type*} [CommRing R]

/-- A five-point configuration in the maximal real subfield. -/
def positions (c : R) : Fin 5 → R := ![0,1,c,c-1,c^2-c]

theorem positions_units (c : R) (hc : c^4 - c^3 - 4*c^2 + 4*c + 1 = 0) :
    ∀ i j : Fin 5, i ≠ j → IsUnit (positions c j - positions c i) := by
  have h₀ : IsUnit c := by
    rw [isUnit_iff_dvd_one]
    refine ⟨-c^3 + c^2 + 4*c - 4, ?_⟩
    linear_combination hc
  have h₁ : IsUnit (c-1) := by
    rw [isUnit_iff_dvd_one]
    refine ⟨-c^3 + 4*c, ?_⟩
    linear_combination hc
  have h₂ : IsUnit (c-2) := by
    rw [isUnit_iff_dvd_one]
    refine ⟨-c^3 - c^2 + 2*c, ?_⟩
    linear_combination hc
  have h₃ : IsUnit (c^2-c-1) := by
    rw [isUnit_iff_dvd_one]
    refine ⟨c^3 + c^2 - 3*c - 2, ?_⟩
    linear_combination (-c - 1) * hc
  have h₄ : ∀ i j : Fin 5, i < j → IsUnit (positions c j - positions c i) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    all_goals simp only [positions, Matrix.cons_val_zero', Matrix.cons_val_succ', sub_zero]
    · exact isUnit_one
    · exact h₀
    · exact h₁
    · convert h₀.mul h₁ using 1
      ring
    · exact h₁
    · convert h₂ using 1
      ring
    · exact h₃
    · convert (isUnit_one : IsUnit (1 : R)).neg using 1
      ring
    · convert h₀.mul h₂ using 1
      ring
    · convert h₁.mul h₁ using 1
      ring
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact h₄ i j h
  · rw [← neg_sub]
    exact (h₄ j i h).neg

end
end Fifteen
