import Mathlib

theorem Conjectures.Goldbach.AntOkPrimeElementAbsnormPrimePower : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (π : NumberField.RingOfIntegers K),
    Prime π →
    ∃ (p f : ℕ), p.Prime ∧ 1 ≤ f ∧ f ≤ Module.finrank ℚ K ∧
      (Ideal.span ({π} : Set (NumberField.RingOfIntegers K))).absNorm = p ^ f) := by
  intro K _ _ π hπ
  have hPprime : (Ideal.span ({π} : Set (NumberField.RingOfIntegers K))).IsPrime :=
    (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  have hP0 : Ideal.span ({π} : Set (NumberField.RingOfIntegers K)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hπ.ne_zero
  haveI : NeZero (Ideal.span ({π} : Set (NumberField.RingOfIntegers K))) := ⟨hP0⟩
  have hp : (Ideal.absNorm (Ideal.under ℤ
      (Ideal.span ({π} : Set (NumberField.RingOfIntegers K))))).Prime :=
    Nat.absNorm_under_prime _
  have hpow := Ideal.pow_inertiaDeg (Ideal.absNorm (Ideal.under ℤ
      (Ideal.span ({π} : Set (NumberField.RingOfIntegers K)))))
      (Ideal.span ({π} : Set (NumberField.RingOfIntegers K)))
  refine ⟨_, _, hp, Ideal.inertiaDeg_pos _ ℤ, ?_, hpow.symm⟩
  have hmem := Int.absNorm_under_mem (Ideal.span ({π} : Set (NumberField.RingOfIntegers K)))
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le (S := NumberField.RingOfIntegers K)
    (I := Ideal.span ({π} : Set (NumberField.RingOfIntegers K)))
    (J := Ideal.span ({((Ideal.absNorm (Ideal.under ℤ
      (Ideal.span ({π} : Set (NumberField.RingOfIntegers K)))) : ℕ) :
        NumberField.RingOfIntegers K)} : Set (NumberField.RingOfIntegers K)))
    (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmem)
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, ← hpow] at hdvd
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
