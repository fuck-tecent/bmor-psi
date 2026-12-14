import Mathlib

theorem Conjectures.Goldbach.AntCycloEightTwoTotallyRamified : (by
  classical
  exact ∃ P : Ideal (NumberField.RingOfIntegers (CyclotomicField 8 ℚ)),
    P.IsPrime ∧ P.absNorm = 2 ∧
    Ideal.span ({(2 : NumberField.RingOfIntegers (CyclotomicField 8 ℚ))} :
      Set (NumberField.RingOfIntegers (CyclotomicField 8 ℚ))) = P ^ 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK : IsCyclotomicExtension {2 ^ (2 + 1)} ℚ (CyclotomicField 8 ℚ) := by
    norm_num
    exact CyclotomicField.isCyclotomicExtension 8 ℚ
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 8 ℚ (CyclotomicField 8 ℚ)) (2 ^ (2 + 1)) := by
    norm_num
  refine ⟨Ideal.span {hζ.toInteger - 1}, ?_, ?_, ?_⟩
  · exact IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one 2 2 hζ
  · exact IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one 2 2 hζ
  · have h := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow 2 2 hζ
    rw [IsCyclotomicExtension.Rat.finrank (2 ^ (2 + 1)) (CyclotomicField 8 ℚ)] at h
    rw [Ideal.map_span, Set.image_singleton] at h
    have h4 : (2 ^ (2 + 1) : ℕ).totient = 4 := by decide
    rw [h4] at h
    simpa using h
