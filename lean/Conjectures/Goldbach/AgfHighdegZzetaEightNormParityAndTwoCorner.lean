import Mathlib

theorem Conjectures.Goldbach.AgfHighdegZzetaEightNormParityAndTwoCorner : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 4 + 1}
    let mk8 : ℤ → ℤ → ℤ → ℤ → Polynomial ℤ ⧸ I := fun a₀ a₁ a₂ a₃ =>
      Ideal.Quotient.mk I
        (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₃ * Polynomial.X ^ 3)
    let nm8 : ℤ → ℤ → ℤ → ℤ → ℤ := fun a₀ a₁ a₂ a₃ =>
      (a₀ ^ 2 - a₂ ^ 2 + 2 * a₁ * a₃) ^ 2 + (2 * a₀ * a₂ - a₁ ^ 2 + a₃ ^ 2) ^ 2
    (∀ a₀ a₁ a₂ a₃ : ℤ, Even (nm8 a₀ a₁ a₂ a₃) ↔ Even (a₀ + a₁ + a₂ + a₃)) ∧
    (nm8 1 1 1 1 = 8 ∧ ¬ Prime (mk8 1 1 1 1)) ∧
    (¬ ∃ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℤ,
      0 < x₀ ∧ 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧ 0 < y₀ ∧ 0 < y₁ ∧ 0 < y₂ ∧ 0 < y₃ ∧
      Prime (mk8 x₀ x₁ x₂ x₃) ∧ Prime (mk8 y₀ y₁ y₂ y₃) ∧
      x₀ + y₀ = 2 ∧ x₁ + y₁ = 2 ∧ x₂ + y₂ = 2 ∧ x₃ + y₃ = 2)) := by
  let X := (Polynomial.X : Polynomial ℤ)
  let I : Ideal (Polynomial ℤ) := Ideal.span {X ^ 4 + 1}
  let x := Ideal.Quotient.mk I X
  have rel : x ^ 4 + 1 = 0 := by
    have t : Ideal.Quotient.mk I (X^4+1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simpa only [map_add,map_pow,map_one] using t
  have bad : ¬ Prime (1 + x + x ^ 2 + x ^ 3) := by
    intro hp
    have hd : 1 + x + x ^ 2 + x ^ 3 ∣ (1+x)^3 := by
      refine ⟨1+x*(1-x^2),?_⟩
      linear_combination x * (1+x) * rel
    have dv := hp.dvd_of_dvd_pow hd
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
    have hh := map_dvd φ dv
    simp only [map_add,map_pow,map_one,hφ] at hh
    rw [show 1 + z + z^2 + z^3 = 0 by unfold z; decide, zero_dvd_iff] at hh
    exact (by unfold z; decide : 1 + z ≠ 0) hh
  dsimp only
  refine ⟨?_,⟨by norm_num,?_⟩,?_⟩
  · intro a b c d
    have sq (u : ℤ) : u ^ 2 % 2 = u % 2 := by
      have e : u ≡ u % 2 [ZMOD 2] := by show u % 2 = u % 2 % 2; simp
      have h := e.pow 2
      unfold Int.ModEq at h
      rw [h]
      rcases (show u % 2 = 0 ∨ u % 2 = 1 by omega) with he|he <;> rw [he] <;> decide
    have h₁ := sq (a ^ 2 - c ^ 2 + 2*b*d)
    have h₂ := sq (2*a*c-b ^ 2 + d ^ 2)
    have sa := sq a
    have sb := sq b
    have sc := sq c
    have sd := sq d
    simp only [Int.even_iff,mul_assoc] at *
    omega
  · simpa [x,X,I] using bad
  · rintro ⟨a,b,c,d,e,f,g,h,ha,hb,hc,hd,he,hf,hg,hh,hp,_,h1,h2,h3,h4⟩
    rw [show a = 1 by omega,show b = 1 by omega,show c = 1 by omega,show d = 1 by omega] at hp
    exact bad (by simpa [x,X,I] using hp)
