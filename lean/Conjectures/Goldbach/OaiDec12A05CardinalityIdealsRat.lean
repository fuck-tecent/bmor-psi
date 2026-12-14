import Mathlib

theorem Conjectures.Goldbach.OaiDec12A05CardinalityIdealsRat : (by
  classical
  exact
    ∀ (n : ℕ), Nat.card {I : Ideal (NumberField.RingOfIntegers ℚ) // I.absNorm = n} = 1) := by
  classical
  intro n
  let A : Ideal (NumberField.RingOfIntegers ℚ) := Ideal.span {↑n}
  have hA : A.absNorm = n := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨A, hA⟩, ?_⟩
  rintro ⟨I, hI⟩
  suffices A = I from Subtype.ext this.symm
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Ideal.absNorm_eq_zero_iff.mp hA, Ideal.absNorm_eq_zero_iff.mp hI]
  have h : A ≤ I := by simpa only [hI] using I.span_singleton_absNorm_le
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr h
  rw [hJ, map_mul, hI] at hA
  have : J = ⊤ :=
    Ideal.absNorm_eq_one_iff.mp (mul_left_cancel₀ hn (hA.trans (mul_one n).symm))
  rw [hJ, this, ← Ideal.one_eq_top, mul_one]
