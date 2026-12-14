import Mathlib

open NumberField Ideal IsCyclotomicExtension.Rat

private theorem unique_at_two_succ (k : ℕ) :
    ∃! P : Ideal (NumberField.RingOfIntegers (CyclotomicField (2 ^ (k + 1)) ℚ)),
      P.IsPrime ∧ P.absNorm = 2 := by
  classical
  let K := CyclotomicField (2 ^ (k + 1)) ℚ
  have : NeZero ((2 ^ (k + 1) : ℕ) : ℚ) := ⟨by positivity⟩
  have : IsCyclotomicExtension {2 ^ (k + 1)} ℚ K := by
    convert! CyclotomicField.isCyclotomicExtension (2 ^ (k + 1)) ℚ using 1
  let ζ := IsCyclotomicExtension.zeta (2 ^ (k + 1)) ℚ K
  have hζ : IsPrimitiveRoot ζ (2 ^ (k + 1)) :=
    IsCyclotomicExtension.zeta_spec (2 ^ (k + 1)) ℚ K
  refine ⟨Ideal.span {hζ.toInteger - 1}, ⟨isPrime_span_zeta_sub_one 2 k hζ,
    absNorm_span_zeta_sub_one 2 k hζ⟩, ?_⟩
  intro P hP
  have : P.IsPrime := hP.1
  have htwo : (2 : NumberField.RingOfIntegers K) ∈ P := by
    simpa only [hP.2, Nat.cast_ofNat] using P.absNorm_mem
  have : P.LiesOver (Ideal.span {(2 : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    refine Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime 2) Ideal.IsPrime.ne_top' ?_
    simpa only [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_ofNat] using htwo
  exact eq_span_zeta_sub_one_of_liesOver 2 k K hζ P

private theorem unique_at_two_zero : ∃! P : Ideal (NumberField.RingOfIntegers (CyclotomicField 1 ℚ)),
    P.IsPrime ∧ P.absNorm = 2 := by
  let R := NumberField.RingOfIntegers (CyclotomicField 1 ℚ)
  let I : Ideal R := Ideal.span {(2 : R)}
  have : NeZero ((1 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {1} ℚ (CyclotomicField 1 ℚ) := by
    convert! CyclotomicField.isCyclotomicExtension 1 ℚ using 1
  have hrank : Module.finrank ℤ R = 1 := by
    rw [NumberField.RingOfIntegers.rank, IsCyclotomicExtension.Rat.finrank 1]
    decide
  have hn : I.absNorm = 2 := by
    change (Ideal.span {((2 : ℕ) : R)}).absNorm = 2
    rw [Ideal.absNorm_span_natCast, hrank, pow_one]
  have hp : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [hn, Nat.irreducible_iff_nat_prime]; exact Nat.prime_two)
  have hne : I ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hn
    contradiction
  refine ⟨I, ⟨hp, hn⟩, ?_⟩
  rintro P ⟨hP, hN⟩
  apply ((hp.isMaximal hne).eq_of_le hP.ne_top ?_).symm
  simpa only [hN, Nat.cast_ofNat] using P.span_singleton_absNorm_le

theorem Conjectures.Goldbach.AntCycloTwoPowerUniqueNormTwoIdeal : (by
  classical
  exact ∀ (k : ℕ),
    ∃! P : Ideal (NumberField.RingOfIntegers (CyclotomicField (2 ^ k) ℚ)),
      P.IsPrime ∧ P.absNorm = 2) := by
  intro k
  cases k with
  | zero =>
    let D (n : ℕ) := ∃! P : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ)),
      P.IsPrime ∧ P.absNorm = 2
    exact (congrArg D (show 2 ^ 0 = (1:ℕ) by decide)).mpr unique_at_two_zero
  | succ k => exact unique_at_two_succ k
