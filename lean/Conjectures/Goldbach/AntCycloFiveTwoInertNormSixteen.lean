import Mathlib

theorem Conjectures.Goldbach.AntCycloFiveTwoInertNormSixteen : (by
  classical
  exact (Ideal.span ({(2 : NumberField.RingOfIntegers (CyclotomicField 5 ℚ))} :
      Set (NumberField.RingOfIntegers (CyclotomicField 5 ℚ)))).IsPrime ∧
    (Ideal.span ({(2 : NumberField.RingOfIntegers (CyclotomicField 5 ℚ))} :
      Set (NumberField.RingOfIntegers (CyclotomicField 5 ℚ)))).absNorm = 16) := by
  classical
  let K := CyclotomicField 5 ℚ
  let R := NumberField.RingOfIntegers K
  let A : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let I : Ideal R := Ideal.span {(2 : R)}
  have : IsCyclotomicExtension {5} ℚ K := by
    convert! CyclotomicField.isCyclotomicExtension 5 ℚ using 1
  have hrank : Module.finrank ℤ R = 4 := by
    rw [NumberField.RingOfIntegers.rank, IsCyclotomicExtension.Rat.finrank 5]
    decide
  have hI : I.absNorm = 16 := by
    change (Ideal.span {((2 : ℕ) : R)}).absNorm = 16
    rw [Ideal.absNorm_span_natCast, hrank]
    decide
  have : A.IsPrime := (Int.ideal_span_isMaximal_of_prime 2).isPrime
  obtain ⟨⟨P, hprime, hover⟩⟩ := A.nonempty_primesOver (S := R)
  have : P.IsPrime := hprime
  have : P.LiesOver (Ideal.span {(2 : ℤ)}) := hover
  have hord : orderOf (2 : ZMod 5) = 4 := by
    apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
    refine ⟨by decide, ?_⟩
    intro m hm hpos
    interval_cases m <;> decide
  have hP : P.absNorm = 16 := by
    rw [← Ideal.pow_inertiaDeg 2 P,
      IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := 5) 2 K P (by decide)]
    simp only [Nat.cast_ofNat, hord]
    decide
  have hle : I ≤ P := by
    change Ideal.span {(2 : R)} ≤ P
    rw [Ideal.span_singleton_le_iff_mem]
    have hmem : (2 : ℤ) ∈ P.comap (algebraMap ℤ R) := by
      change (2 : ℤ) ∈ P.under ℤ
      rw [← hover.over]
      exact Ideal.subset_span (Set.mem_singleton _)
    simpa only [Ideal.mem_comap, map_ofNat] using hmem
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hmul := congrArg Ideal.absNorm hJ
  rw [map_mul, hI, hP] at hmul
  have htop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  have heq : I = P := by simpa [htop] using hJ
  change I.IsPrime ∧ I.absNorm = 16
  exact ⟨heq.symm ▸ hprime, hI⟩
