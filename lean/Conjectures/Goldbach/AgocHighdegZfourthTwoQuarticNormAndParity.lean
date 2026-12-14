import Mathlib

set_option maxHeartbeats 3000000 in
theorem Conjectures.Goldbach.AgocHighdegZfourthTwoQuarticNormAndParity : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 4 - Polynomial.C 2}
    let mkQ : ℤ → ℤ → ℤ → ℤ → Polynomial ℤ ⧸ I := fun a b c d =>
      Ideal.Quotient.mk I
        (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X ^ 3)
    let nmQ : ℤ → ℤ → ℤ → ℤ → ℤ := fun a b c d =>
      (a ^ 2 + 2 * c ^ 2 - 4 * b * d) ^ 2 - 2 * (2 * a * c - b ^ 2 - 2 * d ^ 2) ^ 2
    (nmQ 1 1 0 0 = -1 ∧ IsUnit (mkQ 1 1 0 0)) ∧
    (∀ a b c d : ℤ, Odd (nmQ a b c d) ↔ Odd a) ∧
    (∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ,
      nmQ (a₁ * a₂ + 2 * b₁ * d₂ + 2 * c₁ * c₂ + 2 * d₁ * b₂)
          (a₁ * b₂ + b₁ * a₂ + 2 * c₁ * d₂ + 2 * d₁ * c₂)
          (a₁ * c₂ + b₁ * b₂ + c₁ * a₂ + 2 * d₁ * d₂)
          (a₁ * d₂ + b₁ * c₂ + c₁ * b₂ + d₁ * a₂) =
      nmQ a₁ b₁ c₁ d₁ * nmQ a₂ b₂ c₂ d₂)) := by
  classical
  dsimp only
  refine ⟨⟨by norm_num, ?_⟩, ?_, ?_⟩
  · let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 4 - Polynomial.C 2}
    apply isUnit_iff_exists_inv.mpr
    refine ⟨Ideal.Quotient.mk I (Polynomial.X ^ 3 - Polynomial.X ^ 2 + Polynomial.X - 1), ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I)]
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨1, ?_⟩
    simp
    ring
  · intro a b c d
    simp [Int.odd_sub, Int.odd_pow, Int.odd_add, Int.even_mul, show Even (4 : ℤ) from ⟨2, rfl⟩]
  · intro a b c d e f g h
    ring
