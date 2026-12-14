import Mathlib

theorem Conjectures.Goldbach.GrhInductionEulerUnits : (by
  classical
  exact
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
    (∀ (f q : ℕ) [NeZero f] [NeZero q] (h : f ∣ q) (χ : DirichletCharacter ℂ f)
        (s : ℂ), 0 < s.re → s.re < 1 →
      let U := ∏ p ∈ q.primeFactors, (1 - χ p * (p : ℂ)^(-s))
      U ≠ 0 ∧ (DirichletCharacter.changeLevel h χ).LFunction s = χ.LFunction s * U) ∧
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)) := by
  classical
  intro hGRH
  have aux (f q : ℕ) [NeZero f] [NeZero q] (h : f ∣ q)
      (χ : DirichletCharacter ℂ f) (s : ℂ) (h₀ : 0 < s.re) (h₁ : s.re < 1) :
      let U := ∏ p ∈ q.primeFactors, (1 - χ p * (p : ℂ)^(-s))
      U ≠ 0 ∧ (DirichletCharacter.changeLevel h χ).LFunction s = χ.LFunction s * U := by
    have hs : s ≠ 1 := by rintro rfl; simp at h₁
    refine ⟨Finset.prod_ne_zero_iff.mpr ?_,
      DirichletCharacter.LFunction_changeLevel h χ (Or.inr hs)⟩
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hlt : ‖χ p * (p : ℂ)^(-s)‖ < 1 := by
      rw [norm_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) ?_
      rw [Complex.norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (neg_neg_of_pos h₀)
    intro e
    rw [← sub_eq_zero.mp e, norm_one] at hlt
    exact lt_irrefl _ hlt
  refine ⟨aux,?_⟩
  intro Q hQ χ s h₀ h₁ h
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  obtain ⟨hne,he⟩ := aux χ.conductor Q χ.conductor_dvd_level χ.primitiveCharacter s h₀ h₁
  rw [χ.changeLevel_primitiveCharacter, h] at he
  exact hGRH _ _ χ.primitiveCharacter_isPrimitive s h₀ h₁
    ((mul_eq_zero.mp he.symm).resolve_right hne)
