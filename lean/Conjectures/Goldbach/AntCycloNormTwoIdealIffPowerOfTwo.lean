import Mathlib

theorem Conjectures.Goldbach.AntCycloNormTwoIdealIffPowerOfTwo : (by
  classical
  exact ∀ (n : ℕ) [NeZero n],
    (∃ P : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ)),
      P.IsPrime ∧ P.absNorm = 2) ↔
    (∃ k : ℕ, n = 2 ^ k)) := by
  classical
  have oddf : ∀ (n : ℕ) [NeZero n],
    (∃ p : ℕ, p.Prime ∧ Nat.mod p 2 = 1 ∧ p ∣ n) →
    ∀ P : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ)),
      P.IsPrime → P.absNorm ≠ 2 := by
    intro n _ ⟨p, hp, hodd, hpn⟩ P hP hn
    have hF : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h1 : NeZero ((n : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne n⟩
    have h2 := CyclotomicField.isCyclotomicExtension n ℚ
    have hmax : (Ideal.span {((2 : ℕ) : ℤ)}).IsMaximal := by
      apply PrincipalIdealRing.isMaximal_of_irreducible
      exact Int.prime_two.irreducible
    have hmem : ((2 : ℕ) : NumberField.RingOfIntegers (CyclotomicField n ℚ)) ∈ P := by
      have := Ideal.absNorm_mem P
      rwa [hn] at this
    have hl : P.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by
      constructor
      apply hmax.eq_of_le
      · exact (Ideal.IsPrime.under ℤ P).ne_top
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        show algebraMap ℤ (NumberField.RingOfIntegers (CyclotomicField n ℚ)) ((2 : ℕ) : ℤ) ∈ P
        simpa using hmem
    have h2n : (Ideal.span {((2 : ℕ) : ℤ)}).absNorm = 2 := by
      rw [Ideal.absNorm_span_singleton]
      simp
    have hPn := Ideal.absNorm_pow_inertiaDeg (Ideal.span {((2 : ℕ) : ℤ)}) P
    rw [h2n, hn] at hPn
    have hf : P.inertiaDeg ℤ = 1 := by
      have := Nat.pow_right_injective (le_refl 2) (hPn.trans (pow_one 2).symm)
      exact this
    have key : ∀ m : ℕ, orderOf ((2 : ℕ) : ZMod m) = 1 → m = 1 := by
      intro m hm
      rw [orderOf_eq_one_iff] at hm
      have h3 : ((1 : ℕ) : ZMod m) = 0 := by
        have : ((2 : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) + 1 := by push_cast; ring
        rw [this] at hm
        push_cast
        simpa using hm
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact Nat.dvd_one.mp h3
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 3 with h | h
      · interval_cases p; norm_num at hodd
      · exact h
    obtain ⟨v, m, hmo, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
    rcases v with _ | k
    · rw [pow_zero, one_mul] at hnm
      have hdeg := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := n) (p := 2)
        (hp := hF) (K := CyclotomicField n ℚ) (P := P) (hP₁ := hP) (hP₂ := hl) (hK := h2)
        (by rw [hnm]; exact hmo.not_two_dvd_nat)
      rw [hf] at hdeg
      have := key n hdeg.symm
      rw [this] at hpn
      have := Nat.le_of_dvd one_pos hpn
      omega
    · have hdeg := @IsCyclotomicExtension.Rat.inertiaDeg_eq n m 2 k hF (CyclotomicField n ℚ)
        _ _ P hP hl h2 hnm
        hmo.not_two_dvd_nat
      rw [hf] at hdeg
      have := key m hdeg.symm
      rw [this, mul_one] at hnm
      rw [hnm] at hpn
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpn)
      omega
  intro n _
  constructor
  · rintro ⟨P, hP, hn⟩
    obtain ⟨v, m, hmo, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
    by_cases hm1 : m = 1
    · exact ⟨v, by rw [hnm, hm1, mul_one]⟩
    · exfalso
      obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
      have hqo : Nat.mod q 2 = 1 := by
        have : Odd q := Odd.of_dvd_nat hmo hqm
        exact Nat.odd_iff.mp this
      exact oddf n ⟨q, hq, hqo, hnm ▸ Dvd.dvd.mul_left hqm _⟩ P hP hn
  · rintro ⟨k, rfl⟩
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
