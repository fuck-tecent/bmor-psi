import Mathlib

theorem Conjectures.Goldbach.AntoQuatTwoSevenInfiniteBoundaryPlaneLock : (by
  classical
  exact
    ∀ X Z : ℤ, 2 ≤ X → 2 ≤ Z →
      Even ((2 : ℤ) + (2 : ℤ)) ∧
      ¬ ∃ w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ : ℤ,
        0 < w₁ ∧ 0 < x₁ ∧ 0 < y₁ ∧ 0 < z₁ ∧
        0 < w₂ ∧ 0 < x₂ ∧ 0 < y₂ ∧ 0 < z₂ ∧
        (w₁ ^ 2 + 2 * x₁ ^ 2 + 7 * y₁ ^ 2 + 14 * z₁ ^ 2).natAbs.Prime ∧
        (w₂ ^ 2 + 2 * x₂ ^ 2 + 7 * y₂ ^ 2 + 14 * z₂ ^ 2).natAbs.Prime ∧
        w₁ + w₂ = 2 ∧ x₁ + x₂ = X ∧ y₁ + y₂ = 2 ∧ z₁ + z₂ = Z) := by
  intro X Z _ _
  refine ⟨⟨2, rfl⟩, ?_⟩
  rintro ⟨w,x,y,z,a,b,c,d,hw,_,hy,_,ha,_,hc,_,hp,_,h1,_,h2,_⟩
  have ew : w = 1 := by omega
  have ey : y = 1 := by omega
  rw [ew, ey] at hp
  have hx := sq_nonneg x
  have hz := sq_nonneg z
  norm_num only [one_pow, mul_one] at hp
  rcases hp.eq_two_or_odd with h | h <;> omega
