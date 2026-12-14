import Mathlib

theorem Conjectures.Goldbach.AgfHighdegZzetaTwelveUnitAndCornerObstruction : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 4 - Polynomial.X ^ 2 + 1}
    let mk12 : ℤ → ℤ → ℤ → ℤ → Polynomial ℤ ⧸ I := fun a₀ a₁ a₂ a₃ =>
      Ideal.Quotient.mk I
        (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₃ * Polynomial.X ^ 3)
    let nm12 : ℤ → ℤ → ℤ → ℤ → ℤ := fun a₀ a₁ a₂ a₃ =>
      let u := a₀ ^ 2 - a₂ ^ 2 + 2 * a₁ * a₃ + a₃ ^ 2
      let v := 2 * a₀ * a₂ + a₂ ^ 2 - a₁ ^ 2 - 2 * a₁ * a₃
      u ^ 2 + u * v + v ^ 2
    (nm12 1 1 0 0 = 1 ∧ IsUnit (mk12 1 1 0 0)) ∧
    (¬ ∃ a₀ a₁ a₂ a₃ : ℤ, nm12 a₀ a₁ a₂ a₃ = 2) ∧
    (¬ ∃ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℤ,
      0 < x₀ ∧ 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧ 0 < y₀ ∧ 0 < y₁ ∧ 0 < y₂ ∧ 0 < y₃ ∧
      Prime (mk12 x₀ x₁ x₂ x₃) ∧ Prime (mk12 y₀ y₁ y₂ y₃) ∧
      x₀ + y₀ = 2 ∧ x₁ + y₁ = 2 ∧ x₂ + y₂ = 2 ∧ x₃ + y₃ = 3)) := by
  let X := (Polynomial.X : Polynomial ℤ)
  let I : Ideal (Polynomial ℤ) := Ideal.span {X ^ 4 - X ^ 2 + 1}
  let x := Ideal.Quotient.mk I X
  have rel : x ^ 4 - x ^ 2 + 1 = 0 := by
    have t : Ideal.Quotient.mk I (X^4-X^2+1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simpa only [map_add,map_sub,map_pow,map_one] using t
  have evalAt (R : Type) [CommRing R] (z : R) (hz : z ^ 4 - z ^ 2 + 1 = 0) :
      ∃ φ : (Polynomial ℤ ⧸ I) →+* R, φ x = z := by
    let f : Polynomial ℤ →+* R := (Polynomial.aeval z).toRingHom
    have hi : I ≤ RingHom.ker f := by
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [RingHom.mem_ker, map_add,map_sub,map_pow,map_pow,map_one]
      change (Polynomial.aeval z) Polynomial.X ^ 4 -
        (Polynomial.aeval z) Polynomial.X ^ 2 + 1 = 0
      simpa only [Polynomial.aeval_X] using hz
    exact ⟨Ideal.Quotient.lift I f (fun a ha => RingHom.mem_ker.mp (hi ha)),
      (Ideal.Quotient.lift_mk I f _).trans (Polynomial.aeval_X z)⟩
  have bad : ¬ Prime (1 + x + x ^ 2 + 2 * x ^ 3) := by
    intro hp
    have ident : (1+x+x^2) * (x^3-x^2+x+1) = 1+x+x^2+2*x^3 := by
      linear_combination x * rel
    rcases hp.dvd_or_dvd (show 1+x+x^2+2*x^3 ∣ (1+x+x^2) * (x^3-x^2+x+1)
      from ident.symm.dvd) with h|h
    · obtain ⟨φ,hφ⟩ := evalAt (ZMod 13) 11 (by decide)
      have hh := map_dvd φ h
      simp only [map_add,map_pow,map_one,map_mul,map_ofNat,hφ] at hh
      have hz : (1 + 11 + 11 ^ 2 + 2 * 11 ^ 3 : ZMod 13) = 0 := by decide
      rw [hz,zero_dvd_iff] at hh
      exact (by decide : (1+11+11^2 : ZMod 13) ≠ 0) hh
    · let z : QuadraticAlgebra (ZMod 2) 1 1 := ⟨0,1⟩
      obtain ⟨φ,hφ⟩ := evalAt _ z (by unfold z; decide)
      have hh := map_dvd φ h
      simp only [map_add,map_sub,map_pow,map_one,map_mul,map_ofNat,hφ] at hh
      have hz : 1 + z + z ^ 2 + 2 * z ^ 3 = 0 := by unfold z; decide
      rw [hz,zero_dvd_iff] at hh
      exact (by unfold z; decide : z^3-z^2+z+1 ≠ 0) hh
  have noTwo (u v : ℤ) : u ^ 2 + u*v + v ^ 2 ≠ 2 := by
    intro h
    have r : (u-v) ^ 2 % 3 = 2 := by
      rw [show (u-v)^2 = 2 - 3 * (u*v) by linarith]
      omega
    have e : u-v ≡ (u-v) % 3 [ZMOD 3] := by show (u-v) % 3 = (u-v) % 3 % 3; simp
    have t := e.pow 2
    unfold Int.ModEq at t
    rw [t] at r
    have lo : 0 ≤ (u-v) % 3 := by omega
    have hi : (u-v) % 3 ≤ 2 := by omega
    interval_cases (u-v) % 3 <;> norm_num at r
  dsimp only
  refine ⟨⟨by norm_num,?_⟩,?_,?_⟩
  · apply IsUnit.of_mul_eq_one (x^2-x^3)
    convert (show (1+x)*(x^2-x^3) = 1 by linear_combination -rel) using 2
    simp [x,X,I]
  · rintro ⟨a,b,c,d,h⟩
    exact noTwo _ _ h
  · rintro ⟨a,b,c,d,e,f,g,h,ha,hb,hc,hd,he,hf,hg,hh,hp,hq,h1,h2,h3,h4⟩
    rw [show a = 1 by omega,show b = 1 by omega,show c = 1 by omega] at hp
    rw [show e = 1 by omega,show f = 1 by omega,show g = 1 by omega] at hq
    rcases (show d = 2 ∨ h = 2 by omega) with dd|dh
    · rw [dd] at hp
      exact bad (by simpa [x,X,I,map_ofNat] using hp)
    · rw [dh] at hq
      exact bad (by simpa [x,X,I,map_ofNat] using hq)
