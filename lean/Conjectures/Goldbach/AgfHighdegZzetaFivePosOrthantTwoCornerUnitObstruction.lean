import Mathlib

theorem Conjectures.Goldbach.AgfHighdegZzetaFivePosOrthantTwoCornerUnitObstruction : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1}
    let mk5 : ℤ → ℤ → ℤ → ℤ → Polynomial ℤ ⧸ I := fun a₀ a₁ a₂ a₃ =>
      Ideal.Quotient.mk I
        (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₃ * Polynomial.X ^ 3)
    (IsUnit (mk5 1 1 1 1) ∧ ¬ Prime (mk5 1 1 1 1)) ∧
    (¬ ∃ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℤ,
      0 < x₀ ∧ 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧ 0 < y₀ ∧ 0 < y₁ ∧ 0 < y₂ ∧ 0 < y₃ ∧
      Prime (mk5 x₀ x₁ x₂ x₃) ∧ Prime (mk5 y₀ y₁ y₂ y₃) ∧
      x₀ + y₀ = 2 ∧ x₁ + y₁ = 2 ∧ x₂ + y₂ = 2 ∧ x₃ + y₃ = 2)) := by
  intro I mk5
  have hz : Ideal.Quotient.mk I
      (Polynomial.X^4 + Polynomial.X^3 + Polynomial.X^2 + Polynomial.X + 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simp only [map_add, map_pow, map_one] at hz
  have hu : IsUnit (mk5 1 1 1 1) := by
    apply IsUnit.of_mul_eq_one (-(Ideal.Quotient.mk I Polynomial.X))
    simp only [mk5, map_one, map_add, map_mul, map_pow, one_mul]
    linear_combination -hz
  refine ⟨⟨hu, fun hp => hp.not_isUnit hu⟩, ?_⟩
  rintro ⟨x₀,x₁,x₂,x₃,y₀,y₁,y₂,y₃,h₀,h₁,h₂,h₃,j₀,j₁,j₂,j₃,hp,_,e₀,e₁,e₂,e₃⟩
  rw [show x₀ = 1 by omega, show x₁ = 1 by omega, show x₂ = 1 by omega, show x₃ = 1 by omega] at hp
  exact hp.not_isUnit hu
