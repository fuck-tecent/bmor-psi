import Mathlib

theorem Conjectures.Cuts.Refute31f90bdaf39217817d55fef5 : ¬ (by
    classical
    exact ∀ (K : Type) [Field K] [NumberField K]
      (P : Ideal (NumberField.RingOfIntegers K)) [hP : P.IsPrime],
      IsField (NumberField.RingOfIntegers K ⧸ P) ∧
        Nat.card (NumberField.RingOfIntegers K ⧸ P) = P.absNorm) := by
  intro hall
  have hspec := hall ℚ (⊥ : Ideal (NumberField.RingOfIntegers ℚ))
  have hf : IsField (NumberField.RingOfIntegers ℚ ⧸ (⊥ : Ideal (NumberField.RingOfIntegers ℚ))) :=
    hspec.1
  have h2ne : Ideal.Quotient.mk (⊥ : Ideal (NumberField.RingOfIntegers ℚ)) (2 : NumberField.RingOfIntegers ℚ) ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at h0
    have hv := congr_arg (algebraMap (NumberField.RingOfIntegers ℚ) ℚ) h0
    simp at hv
  obtain ⟨y, hy⟩ := hf.mul_inv_cancel h2ne
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmul : Ideal.Quotient.mk (⊥ : Ideal (NumberField.RingOfIntegers ℚ))
      ((2 : NumberField.RingOfIntegers ℚ) * x - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hy, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot, sub_eq_zero] at hmul
  have hint : IsIntegral ℤ (algebraMap (NumberField.RingOfIntegers ℚ) ℚ x) := x.2
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hv := congr_arg (algebraMap (NumberField.RingOfIntegers ℚ) ℚ) hmul
  simp only [map_mul, map_ofNat, map_one] at hv
  rw [← hz] at hv
  simp only [eq_intCast] at hv
  have hz_int : (2 : ℤ) * z = 1 := by exact_mod_cast hv
  omega
