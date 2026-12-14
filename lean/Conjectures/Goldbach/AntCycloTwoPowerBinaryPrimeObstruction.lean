import Mathlib

theorem Conjectures.Goldbach.AntCycloTwoPowerBinaryPrimeObstruction : (by
  classical
  exact ∀ (k : ℕ),
    ∃ P : Ideal (NumberField.RingOfIntegers (CyclotomicField (2 ^ k) ℚ)),
      P.IsPrime ∧ P.absNorm = 2 ∧
      ∀ p q : NumberField.RingOfIntegers (CyclotomicField (2 ^ k) ℚ),
        Prime p → Prime q → p ∉ P → q ∉ P → p + q ∈ P) := by
  classical
  have two : ∀ (R : Type) [CommRing R] (P : Ideal R), Nat.card (R ⧸ P) = 2 →
      ∀ x y : R, x ∉ P → y ∉ P → x + y ∈ P := by
    intro R _ P hcard x y hx hy
    have hfin : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype (R ⧸ P) := Fintype.ofFinite _
    have hne : (0 : R ⧸ P) ≠ 1 := by
      intro h
      have hs : Subsingleton (R ⧸ P) := subsingleton_of_zero_eq_one h
      have := Nat.card_unique (α := R ⧸ P)
      omega
    have huniv : (Finset.univ : Finset (R ⧸ P)) = {0, 1} := by
      symm
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hne, ← Nat.card_eq_fintype_card, hcard]
    have hall : ∀ z : R ⧸ P, z = 0 ∨ z = 1 := by
      intro z
      have hz : z ∈ (Finset.univ : Finset _) := Finset.mem_univ z
      rw [huniv] at hz
      simpa using hz
    have h11 : (1 + 1 : R ⧸ P) = 0 := by
      rcases hall (1 + 1) with h | h
      · exact h
      · exact absurd (by simpa using h : (1 : R ⧸ P) = 0).symm hne
    have hx1 : Ideal.Quotient.mk P x = 1 := by
      rcases hall (Ideal.Quotient.mk P x) with h | h
      · exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp h) hx
      · exact h
    have hy1 : Ideal.Quotient.mk P y = 1 := by
      rcases hall (Ideal.Quotient.mk P y) with h | h
      · exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp h) hy
      · exact h
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, hx1, hy1, h11]
  have ex : ∀ k : ℕ, ∃ P : Ideal (NumberField.RingOfIntegers (CyclotomicField (2 ^ k) ℚ)),
      P.IsPrime ∧ P.absNorm = 2 := by
    intro k
    rcases k with _ | j
    · have h1 : NeZero (((2 ^ 0 : ℕ)) : ℚ) := ⟨by norm_num⟩
      have h2 := CyclotomicField.isCyclotomicExtension (2 ^ 0) ℚ
      have hfr : Module.finrank ℚ (CyclotomicField (2 ^ 0) ℚ) = 1 := by
        refine (@IsCyclotomicExtension.finrank (2 ^ 0) _ ℚ (CyclotomicField (2 ^ 0) ℚ) _ _ _ _ h2
          (Polynomial.cyclotomic.irreducible_rat (by norm_num))).trans ?_
        simp
      have hN : (Ideal.span {(2 : NumberField.RingOfIntegers (CyclotomicField (2 ^ 0) ℚ))}).absNorm
          = 2 := by
        rw [Ideal.absNorm_span_singleton]
        have : (2 : NumberField.RingOfIntegers (CyclotomicField (2 ^ 0) ℚ)) = algebraMap ℤ _ 2 := by
          simp
        rw [this, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, hfr]
        rfl
      refine ⟨Ideal.span {(2 : NumberField.RingOfIntegers (CyclotomicField (2 ^ 0) ℚ))}, ?_, hN⟩
      apply Ideal.isPrime_of_irreducible_absNorm
      rw [hN]; exact Nat.prime_two
    · have hF : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h1 : NeZero (((2 ^ (j + 1) : ℕ)) : ℚ) := ⟨by positivity⟩
      have h2 := CyclotomicField.isCyclotomicExtension (2 ^ (j + 1)) ℚ
      have hζ := @IsCyclotomicExtension.zeta_spec (2 ^ (j + 1)) _ ℚ
        (CyclotomicField (2 ^ (j + 1)) ℚ) _ _ _ h2
      refine ⟨Ideal.span {hζ.toInteger - 1}, ?_, ?_⟩
      · exact @IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one 2 j hF _ _ _ h2 _ hζ
      · exact @IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one 2 j hF _ _ _ h2 _ hζ
  intro k
  obtain ⟨P, hP, hn⟩ := ex k
  refine ⟨P, hP, hn, ?_⟩
  intro p q _ _ hp hq
  apply two _ P _ p q hp hq
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  exact hn
