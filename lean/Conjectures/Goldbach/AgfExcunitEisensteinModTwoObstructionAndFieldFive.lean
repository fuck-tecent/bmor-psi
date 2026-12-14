import Mathlib

theorem Conjectures.Goldbach.AgfExcunitEisensteinModTwoObstructionAndFieldFive : (by
  classical
  exact
    (let I₂ : Ideal (QuadraticAlgebra ℤ (-1) (-1)) := Ideal.span {(2 : QuadraticAlgebra ℤ (-1) (-1))}
     let qω : QuadraticAlgebra ℤ (-1) (-1) ⧸ I₂ := Ideal.Quotient.mk I₂ ⟨0, 1⟩
     ¬ ∃ u v : QuadraticAlgebra ℤ (-1) (-1) ⧸ I₂,
       IsUnit u ∧ IsUnit (1 - u) ∧ IsUnit v ∧ IsUnit (1 - v) ∧ u + v = qω) ∧
    (∀ (F : Type) [Field F] [Fintype F], 5 ≤ Fintype.card F →
      ∀ a : F, ∃ u v : F, IsUnit u ∧ IsUnit (1 - u) ∧ IsUnit v ∧ IsUnit (1 - v) ∧ u + v = a)) := by
  refine ⟨?_, ?_⟩
  · intro I₂ qω
    rintro ⟨u, v, hu, hu1, hv, hv1, huv⟩
    have hmem : ∀ x : QuadraticAlgebra ℤ (-1) (-1), Ideal.Quotient.mk I₂ x = 0 →
        Even x.re ∧ Even x.im := by
      intro x hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
      obtain ⟨z, rfl⟩ := hx
      constructor
      · exact ⟨z.re, by simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring⟩
      · exact ⟨z.im, by simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring⟩
    have key : ∀ x : QuadraticAlgebra ℤ (-1) (-1), IsUnit (Ideal.Quotient.mk I₂ x) →
        ¬ (Even x.re ∧ Even x.im) := by
      rintro x hx ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
      have h0 : Ideal.Quotient.mk I₂ x = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        refine ⟨⟨r, s⟩, ?_⟩
        ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> omega
      rw [h0] at hx
      have h01 := isUnit_zero_iff.mp hx
      have := hmem 1 (by rw [map_one]; exact h01.symm)
      exact Int.not_even_one this.1
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_one (Ideal.Quotient.mk I₂), ← map_sub] at hu1 hv1
    have k1 := key _ hu
    have k2 := key _ hu1
    have k3 := key _ hv
    have k4 := key _ hv1
    have h2 : Ideal.Quotient.mk I₂ (x + y - ⟨0, 1⟩) = 0 := by
      rw [map_sub, map_add, huv]
      exact sub_self _
    have k5 := (hmem _ h2).2
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one, QuadraticAlgebra.im_add, Int.even_iff, not_and_or] at k1 k2 k3 k4 k5
    omega
  · intro F _ _ hF a
    classical
    obtain ⟨u, hu⟩ : ∃ u : F, u ∉ ({0, 1, a, a - 1} : Finset F) := by
      by_contra h
      simp only [not_exists, not_not] at h
      have hs : (Finset.univ : Finset F) ⊆ {0, 1, a, a - 1} := fun x _ => h x
      have h1 := Finset.card_le_card hs
      have h2 : ({0, 1, a, a - 1} : Finset F).card ≤ 4 := Finset.card_le_four
      rw [Finset.card_univ] at h1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    obtain ⟨h0, h1, ha, ha1⟩ := hu
    refine ⟨u, a - u, ?_, ?_, ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr h0
    · exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h1))
    · exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ha))
    · refine isUnit_iff_ne_zero.mpr ?_
      intro h
      apply ha1
      linear_combination h
    · ring
