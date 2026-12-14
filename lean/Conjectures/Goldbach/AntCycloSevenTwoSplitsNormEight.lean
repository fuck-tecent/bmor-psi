import Mathlib

theorem Conjectures.Goldbach.AntCycloSevenTwoSplitsNormEight : (by
  classical
  exact ∃ P Q : Ideal (NumberField.RingOfIntegers (CyclotomicField 7 ℚ)),
    P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧
    P.absNorm = 8 ∧ Q.absNorm = 8 ∧
    Ideal.span ({(2 : NumberField.RingOfIntegers (CyclotomicField 7 ℚ))} :
      Set (NumberField.RingOfIntegers (CyclotomicField 7 ℚ))) = P * Q) := by
  classical
  have hF : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : NeZero ((7 : ℕ) : ℚ) := ⟨by norm_num⟩
  have h2 := CyclotomicField.isCyclotomicExtension 7 ℚ
  have hfr : Module.finrank ℚ (CyclotomicField 7 ℚ) = 6 := by
    refine (@IsCyclotomicExtension.finrank 7 _ ℚ (CyclotomicField 7 ℚ) _ _ _ _ h2
      (Polynomial.cyclotomic.irreducible_rat (by norm_num))).trans ?_
    rw [Nat.totient_prime (by norm_num)]
  have hN : (Ideal.span ({(2 : NumberField.RingOfIntegers (CyclotomicField 7 ℚ))} :
      Set (NumberField.RingOfIntegers (CyclotomicField 7 ℚ)))).absNorm = 64 := by
    rw [Ideal.absNorm_span_singleton]
    have : (2 : NumberField.RingOfIntegers (CyclotomicField 7 ℚ)) = algebraMap ℤ _ 2 := by simp
    rw [this, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, hfr]
    rfl
  have hmax : (Ideal.span {((2 : ℕ) : ℤ)}).IsMaximal := by
    apply PrincipalIdealRing.isMaximal_of_irreducible
    exact Int.prime_two.irreducible
  have hlies : ∀ P : Ideal (NumberField.RingOfIntegers (CyclotomicField 7 ℚ)), P.IsMaximal →
      (2 : NumberField.RingOfIntegers (CyclotomicField 7 ℚ)) ∈ P →
      P.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by
    intro P hPm h2P
    constructor
    apply hmax.eq_of_le
    · exact (Ideal.IsPrime.under ℤ P).ne_top
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show algebraMap ℤ (NumberField.RingOfIntegers (CyclotomicField 7 ℚ)) ((2 : ℕ) : ℤ) ∈ P
      simpa using h2P
  have hord : orderOf ((2 : ℕ) : ZMod 7) = 3 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, ?_⟩
    intro m hm hm0
    interval_cases m <;> decide
  have h2n : (Ideal.span {((2 : ℕ) : ℤ)}).absNorm = 2 := by
    rw [Ideal.absNorm_span_singleton]
    simp
  have hnorm8 : ∀ P : Ideal (NumberField.RingOfIntegers (CyclotomicField 7 ℚ)), P.IsMaximal →
      (2 : NumberField.RingOfIntegers (CyclotomicField 7 ℚ)) ∈ P → P.absNorm = 8 := by
    intro P hPm h2P
    have hl := hlies P hPm h2P
    have hdeg := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := 7) (p := 2)
      (hp := hF) (K := CyclotomicField 7 ℚ) (P := P) (hP₁ := hPm.isPrime) (hP₂ := hl) (hK := h2)
      (by norm_num)
    rw [hord] at hdeg
    have hPn := Ideal.absNorm_pow_inertiaDeg (Ideal.span {((2 : ℕ) : ℤ)}) P
    rw [hdeg, h2n] at hPn
    rw [← hPn]
    norm_num
  have hne : (Ideal.span ({(2 : NumberField.RingOfIntegers (CyclotomicField 7 ℚ))} :
      Set (NumberField.RingOfIntegers (CyclotomicField 7 ℚ)))) ≠ ⊤ := by
    intro h
    rw [h, Ideal.absNorm_top] at hN
    norm_num at hN
  obtain ⟨P, hPm, hle⟩ := Ideal.exists_le_maximal _ hne
  have h2P : (2 : NumberField.RingOfIntegers (CyclotomicField 7 ℚ)) ∈ P :=
    hle (Ideal.mem_span_singleton_self _)
  have hP8 := hnorm8 P hPm h2P
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hJn := congrArg Ideal.absNorm hJ
  rw [map_mul, hN, hP8] at hJn
  have hJ8 : Ideal.absNorm J = 8 := by omega
  have hJne : J ≠ ⊤ := by
    intro h
    rw [h, Ideal.absNorm_top] at hJ8
    norm_num at hJ8
  obtain ⟨Q, hQm, hJQ⟩ := Ideal.exists_le_maximal _ hJne
  have h2Q : (2 : NumberField.RingOfIntegers (CyclotomicField 7 ℚ)) ∈ Q := by
    apply hJQ
    have : (2 : NumberField.RingOfIntegers (CyclotomicField 7 ℚ)) ∈ P * J := by
      rw [← hJ]; exact Ideal.mem_span_singleton_self _
    exact Ideal.mul_le_left (by rwa [mul_comm] at this)
  have hQ8 := hnorm8 Q hQm h2Q
  obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.mpr hJQ
  have hJ'n := congrArg Ideal.absNorm hJ'
  rw [map_mul, hJ8, hQ8] at hJ'n
  have hJ'1 : Ideal.absNorm J' = 1 := by omega
  rw [Ideal.absNorm_eq_one_iff] at hJ'1
  rw [hJ'1, Ideal.mul_top] at hJ'
  rw [hJ'] at hJ
  refine ⟨P, Q, hPm.isPrime, hQm.isPrime, ?_, hP8, hQ8, hJ⟩
  rintro rfl
  have hl := hlies P hPm h2P
  have hram := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (m := 7) (p := 2)
    (hp := hF) (K := CyclotomicField 7 ℚ) (P := P) (hP₁ := hPm.isPrime) (hP₂ := hl) (hK := h2)
    (by norm_num)
  have hmap : (Ideal.span {((2 : ℕ) : ℤ)}).map
      (algebraMap ℤ (NumberField.RingOfIntegers (CyclotomicField 7 ℚ))) = P ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, sq, ← hJ]
    simp
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hP8
    norm_num at hP8
  have hm := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {((2 : ℕ) : ℤ)}) P
    (by rw [hmap]; exact pow_ne_zero 2 hP0)
  rw [hmap, multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime hP0 hPm.isPrime), hram] at hm
  norm_num at hm
