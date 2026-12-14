import Mathlib

theorem Conjectures.Goldbach.AgfHighdegBiquadZiSqrtTwoIndexTwoSubring : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 4 + 1}
    let mk8 : ℤ → ℤ → ℤ → ℤ → Polynomial ℤ ⧸ I := fun a₀ a₁ a₂ a₃ =>
      Ideal.Quotient.mk I
        (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₃ * Polynomial.X ^ 3)
    (mk8 0 1 0 (-1)) ^ 2 = mk8 2 0 0 0 ∧
    (mk8 0 0 1 0) ^ 2 = mk8 (-1) 0 0 0 ∧
    (∀ c₀ c₁ c₂ c₃ : ℤ,
      ∃ a₀ a₁ a₂ a₃ : ℤ,
        Even (a₁ - a₃) ∧
        mk8 c₀ 0 c₁ 0 + mk8 c₂ 0 c₃ 0 * mk8 0 1 0 (-1) = mk8 a₀ a₁ a₂ a₃) ∧
    (¬ ∃ c₀ c₁ c₂ c₃ : ℤ,
      mk8 c₀ 0 c₁ 0 + mk8 c₂ 0 c₃ 0 * mk8 0 1 0 (-1) = mk8 0 1 0 0)) := by
  let X := (Polynomial.X : Polynomial ℤ)
  let I : Ideal (Polynomial ℤ) := Ideal.span {X ^ 4 + 1}
  let x := Ideal.Quotient.mk I X
  have rel : x ^ 4 + 1 = 0 := by
    have t : Ideal.Quotient.mk I (X^4+1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simpa only [map_add,map_pow,map_one] using t
  let r : ℤ →+* (Polynomial ℤ ⧸ I) := (Ideal.Quotient.mk I).comp Polynomial.C
  have normal (a b c d : ℤ) :
      Ideal.Quotient.mk I (Polynomial.C a + Polynomial.C b * X +
        Polynomial.C c * X ^ 2 + Polynomial.C d * X ^ 3) =
      r a + r b * x + r c * x ^ 2 + r d * x ^ 3 := by
    simp only [map_add,map_mul,map_pow,RingHom.comp_apply,r,x]
  let mk := fun a b c d : ℤ => Ideal.Quotient.mk I (Polynomial.C a + Polynomial.C b * X +
        Polynomial.C c * X ^ 2 + Polynomial.C d * X ^ 3)
  have m0 (a b : ℤ) : mk a 0 b 0 = r a + r b * x^2 := by
    unfold mk
    rw [normal]
    simp
  have m1 : mk 0 1 0 (-1) = x-x^3 := by
    unfold mk
    rw [normal]
    simp [sub_eq_add_neg] <;> ring
  have m2 : mk 0 1 0 0 = x := by
    unfold mk
    rw [normal]
    simp
  change (mk 0 1 0 (-1))^2 = mk 2 0 0 0 ∧ (mk 0 0 1 0)^2 = mk (-1) 0 0 0 ∧
    (∀ a b c d : ℤ, ∃ u v w t : ℤ, Even (v-t) ∧
      mk a 0 b 0 + mk c 0 d 0 * mk 0 1 0 (-1) = mk u v w t) ∧
    (¬ ∃ a b c d : ℤ, mk a 0 b 0 + mk c 0 d 0 * mk 0 1 0 (-1) = mk 0 1 0 0)
  simp only [m0,m1,m2,map_zero,map_one,map_neg,map_ofNat,zero_mul,one_mul,zero_add,add_zero]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (x^2-2) * rel
  · linear_combination rel
  · intro a b c d
    refine ⟨a,c+d,b,d-c,⟨c,by ring⟩,?_⟩
    unfold mk
    rw [normal,map_add,map_sub]
    linear_combination -(r d) * x * rel
  · rintro ⟨a,b,c,d,h⟩
    let z : QuadraticAlgebra (ZMod 2) 0 0 := ⟨1,1⟩
    let f : Polynomial ℤ →+* QuadraticAlgebra (ZMod 2) 0 0 :=
      (Polynomial.aeval z).toRingHom
    have hi : I ≤ RingHom.ker f := by
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [RingHom.mem_ker, map_add,map_pow,map_one]
      change (Polynomial.aeval z) Polynomial.X ^ 4 + 1 = 0
      rw [Polynomial.aeval_X]
      unfold z
      decide
    let φ := Ideal.Quotient.lift I f (fun a ha => RingHom.mem_ker.mp (hi ha))
    have hφ : φ x = z := (Ideal.Quotient.lift_mk I f _).trans (Polynomial.aeval_X z)
    have hz : z ^ 2 = 1 := by unfold z; decide
    have hz' : z ^ 3 = z := by unfold z; decide
    have hh := congrArg φ h
    have hr (m : ℤ) : φ (r m) = (m : QuadraticAlgebra (ZMod 2) 0 0) := by
      simpa only [RingHom.comp_apply,Int.cast_id] using map_intCast (φ.comp r) m
    simp only [map_add,map_mul,map_sub,map_pow,hr,hφ,hz,hz',sub_self,mul_zero,add_zero,mul_one] at hh
    have him := congrArg QuadraticAlgebra.im hh
    simp [z] at him
