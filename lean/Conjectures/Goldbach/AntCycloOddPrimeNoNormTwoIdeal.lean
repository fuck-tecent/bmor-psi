import Mathlib

theorem Conjectures.Goldbach.AntCycloOddPrimeNoNormTwoIdeal : (by
  classical
  exact ∀ (p : ℕ) [Fact p.Prime],
    p % 2 = 1 →
    ∀ P : Ideal (NumberField.RingOfIntegers (CyclotomicField p ℚ)),
      P.IsPrime → P.absNorm ≠ 2) := by
  classical
  intro p _ hodd P _ hnorm
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have : NeZero p := ⟨by omega⟩
  have h1 : NeZero ((p : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne p⟩
  have h2 := CyclotomicField.isCyclotomicExtension p ℚ
  have hζ := @IsCyclotomicExtension.zeta_spec p _ ℚ (CyclotomicField p ℚ) _ _ _ h2
  have hζi := hζ.toInteger_isPrimitiveRoot
  have hsum := hζi.geom_sum_eq_zero hp1
  have hcard : Nat.card (NumberField.RingOfIntegers (CyclotomicField p ℚ) ⧸ P) = 2 := by
    rw [← hnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfin : Finite (NumberField.RingOfIntegers (CyclotomicField p ℚ) ⧸ P) :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (NumberField.RingOfIntegers (CyclotomicField p ℚ) ⧸ P) := Fintype.ofFinite _
  have hne : (0 : NumberField.RingOfIntegers (CyclotomicField p ℚ) ⧸ P) ≠ 1 := by
    intro h
    have hs : Subsingleton (NumberField.RingOfIntegers (CyclotomicField p ℚ) ⧸ P) :=
      subsingleton_of_zero_eq_one h
    have := Nat.card_unique (α := NumberField.RingOfIntegers (CyclotomicField p ℚ) ⧸ P)
    · omega
  have huniv : (Finset.univ : Finset (NumberField.RingOfIntegers (CyclotomicField p ℚ) ⧸ P))
      = {0, 1} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne, ← Nat.card_eq_fintype_card, hcard]
  have hall : ∀ x : NumberField.RingOfIntegers (CyclotomicField p ℚ) ⧸ P, x = 0 ∨ x = 1 := by
    intro x
    have hx : x ∈ (Finset.univ : Finset _) := Finset.mem_univ x
    rw [huniv] at hx
    simpa using hx
  have h11 : (1 + 1 : NumberField.RingOfIntegers (CyclotomicField p ℚ) ⧸ P) = 0 := by
    rcases hall (1 + 1) with h | h
    · exact h
    · exact absurd (by simp at h :
        (1 : NumberField.RingOfIntegers (CyclotomicField p ℚ) ⧸ P) = 0).symm hne
  have hzpow : Ideal.Quotient.mk P hζ.toInteger ^ p = 1 := by
    rw [← map_pow, hζi.pow_eq_one, map_one]
  have hz1 : Ideal.Quotient.mk P hζ.toInteger = 1 := by
    rcases hall (Ideal.Quotient.mk P hζ.toInteger) with h | h
    · rw [h, zero_pow (by omega)] at hzpow
      exact absurd hzpow hne
    · exact h
  have hs := congrArg (Ideal.Quotient.mk P) hsum
  rw [map_sum, map_zero] at hs
  simp only [map_pow, hz1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hs
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  have hpc := congrArg (Nat.cast : ℕ → NumberField.RingOfIntegers (CyclotomicField p ℚ) ⧸ P) hk
  push_cast at hpc
  rw [hpc] at hs
  have h2' : (2 : NumberField.RingOfIntegers (CyclotomicField p ℚ) ⧸ P) = 0 := by
    rw [← one_add_one_eq_two]; exact h11
  rw [h2', zero_mul, zero_add] at hs
  exact hne hs.symm
