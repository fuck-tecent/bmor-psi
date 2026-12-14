import Mathlib

namespace AlgfMvPoly37Aux

private lemma int_prime_of_mvpoly_C_irred {k : ℕ} {a : ℤ}
    (hirr : Irreducible (MvPolynomial.C a : MvPolynomial (Fin k) ℤ)) :
    a.natAbs.Prime := by
  have hirr_int : Irreducible a := by
    refine ⟨fun hu => hirr.not_isUnit (hu.map MvPolynomial.C), fun x y hxy => ?_⟩
    have hC : (MvPolynomial.C a : MvPolynomial (Fin k) ℤ) = MvPolynomial.C x * MvPolynomial.C y := by
      rw [← map_mul, hxy]
    rcases hirr.isUnit_or_isUnit hC with hx | hy
    · left
      have := hx.map (MvPolynomial.constantCoeff (σ := Fin k) (R := ℤ))
      simpa using this
    · right
      have := hy.map (MvPolynomial.constantCoeff (σ := Fin k) (R := ℤ))
      simpa using this
  exact Int.prime_iff_natAbs_prime.mp (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr_int)

end AlgfMvPoly37Aux

theorem Conjectures.Goldbach.AlgfMvpolyIntDegZeroObstructionThirtyseven : (by
  classical
  exact ∀ (k : ℕ), 2 ≤ k →
    ¬ ∃ g h : MvPolynomial (Fin k) ℤ,
      g.totalDegree = 0 ∧ h.totalDegree = 0 ∧
      Irreducible g ∧ Irreducible h ∧
      g + h = MvPolynomial.C (37 : ℤ)) := by
  intro k _
  rintro ⟨g, h, hg0, hh0, hgi, hhi, hsum⟩
  have hgC : g = MvPolynomial.C (MvPolynomial.constantCoeff g) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hg0
  have hhC : h = MvPolynomial.C (MvPolynomial.constantCoeff h) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hh0
  set a : ℤ := MvPolynomial.constantCoeff g
  set b : ℤ := MvPolynomial.constantCoeff h
  rw [hgC] at hgi
  rw [hhC] at hhi
  have hap : a.natAbs.Prime := AlgfMvPoly37Aux.int_prime_of_mvpoly_C_irred hgi
  have hbp : b.natAbs.Prime := AlgfMvPoly37Aux.int_prime_of_mvpoly_C_irred hhi
  have hab : a + b = 37 := by
    have := congrArg MvPolynomial.constantCoeff hsum
    simpa [a, b, map_ofNat] using this
  have hcase : a.natAbs = 2 ∨ b.natAbs = 2 := by
    by_contra hneither
    push Not at hneither
    have ha_odd : a.natAbs % 2 = 1 := by
      rcases hap.odd_of_ne_two hneither.1 with ⟨t, ht⟩; omega
    have hb_odd : b.natAbs % 2 = 1 := by
      rcases hbp.odd_of_ne_two hneither.2 with ⟨t, ht⟩; omega
    omega
  rcases hcase with ha2 | hb2
  · have hb_val : b.natAbs = 35 ∨ b.natAbs = 39 := by omega
    rcases hb_val with h35 | h39
    · rw [h35] at hbp; exact (by decide : ¬ Nat.Prime 35) hbp
    · rw [h39] at hbp; exact (by decide : ¬ Nat.Prime 39) hbp
  · have ha_val : a.natAbs = 35 ∨ a.natAbs = 39 := by omega
    rcases ha_val with h35 | h39
    · rw [h35] at hap; exact (by decide : ¬ Nat.Prime 35) hap
    · rw [h39] at hap; exact (by decide : ¬ Nat.Prime 39) hap
