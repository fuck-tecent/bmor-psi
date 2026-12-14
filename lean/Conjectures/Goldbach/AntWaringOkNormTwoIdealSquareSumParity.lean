import Mathlib

theorem Conjectures.Goldbach.AntWaringOkNormTwoIdealSquareSumParity : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K))
    (m : ℕ) (p q : NumberField.RingOfIntegers K),
    P.absNorm = 2 → 1 ≤ m → Prime p → Prime q → p ∉ P → q ∉ P →
    p ^ m + q ^ m ∈ P) := by
  classical
  intro K _ _ P m p q hP _ _ _ hp hq
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ P) = 2 := by
    rw [← hP, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfin : Finite (NumberField.RingOfIntegers K ⧸ P) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (NumberField.RingOfIntegers K ⧸ P) := Fintype.ofFinite _
  have hne : (0 : NumberField.RingOfIntegers K ⧸ P) ≠ 1 := by
    intro h
    have hs : Subsingleton (NumberField.RingOfIntegers K ⧸ P) := subsingleton_of_zero_eq_one h
    have := Nat.card_unique (α := NumberField.RingOfIntegers K ⧸ P)
    · omega
  have huniv : (Finset.univ : Finset (NumberField.RingOfIntegers K ⧸ P)) = {0, 1} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne, ← Nat.card_eq_fintype_card, hcard]
  have hall : ∀ x : NumberField.RingOfIntegers K ⧸ P, x = 0 ∨ x = 1 := by
    intro x
    have hx : x ∈ (Finset.univ : Finset _) := Finset.mem_univ x
    rw [huniv] at hx
    simpa using hx
  have h1 : Ideal.Quotient.mk P p = 1 := by
    rcases hall (Ideal.Quotient.mk P p) with h | h
    · exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp h) hp
    · exact h
  have h2 : Ideal.Quotient.mk P q = 1 := by
    rcases hall (Ideal.Quotient.mk P q) with h | h
    · exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp h) hq
    · exact h
  have h11 : (1 + 1 : NumberField.RingOfIntegers K ⧸ P) = 0 := by
    rcases hall (1 + 1) with h | h
    · exact h
    · exact absurd (by simpa using h : (1 : NumberField.RingOfIntegers K ⧸ P) = 0).symm hne
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, map_pow, h1, h2, one_pow, h11]
