import Mathlib

namespace Conjectures.Goldbach.AntOkNormTwoSplitIndexFourAux

theorem two {K : Type} [Field K] [NumberField K] (P : Ideal (NumberField.RingOfIntegers K))
    (h : P.absNorm = 2) :
    ∃ y : NumberField.RingOfIntegers K ⧸ P, y ≠ 0 ∧
      (∀ t : NumberField.RingOfIntegers K ⧸ P, t ≠ 0 → t = y) ∧ y + y = 0 := by
  have h1 := Ideal.absNorm_apply P
  rw [Submodule.cardQuot_apply] at h1
  have hc : Nat.card (NumberField.RingOfIntegers K ⧸ P) = 2 := h1.symm.trans h
  obtain ⟨y, hy, huniq⟩ :=
    (Nat.card_eq_two_iff' (0 : NumberField.RingOfIntegers K ⧸ P)).mp hc
  refine ⟨y, hy, huniq, ?_⟩
  by_contra hne
  have e3 := huniq _ hne
  exact hy (add_left_cancel (e3.trans (add_zero y).symm))

theorem sum2 {K : Type} [Field K] [NumberField K] (P : Ideal (NumberField.RingOfIntegers K))
    (h : P.absNorm = 2) (p q : NumberField.RingOfIntegers K) (hp : p ∉ P) (hq : q ∉ P) :
    p + q ∈ P := by
  obtain ⟨y, hy, huniq, hyy⟩ := two P h
  have e1 := huniq (Ideal.Quotient.mk P p) (fun h0 => hp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  have e2 := huniq (Ideal.Quotient.mk P q) (fun h0 => hq (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_add, e1, e2]
  exact hyy

theorem sum3 {K : Type} [Field K] [NumberField K] (P : Ideal (NumberField.RingOfIntegers K))
    (h : P.absNorm = 2) (p q r : NumberField.RingOfIntegers K)
    (hp : p ∉ P) (hq : q ∉ P) (hr : r ∉ P) : p + q + r ∉ P := by
  obtain ⟨y, hy, huniq, hyy⟩ := two P h
  have e1 := huniq (Ideal.Quotient.mk P p) (fun h0 => hp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  have e2 := huniq (Ideal.Quotient.mk P q) (fun h0 => hq (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  have e3 := huniq (Ideal.Quotient.mk P r) (fun h0 => hr (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  intro hmem
  have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_add, map_add, e1, e2, e3, hyy, zero_add] at h0
  exact hy h0

theorem maxi {K : Type} [Field K] [NumberField K] (P : Ideal (NumberField.RingOfIntegers K))
    (h : P.absNorm = 2) : P.IsMaximal := by
  have hirr : Irreducible (Ideal.absNorm P) := by
    rw [h]
    exact Nat.prime_two
  have hp : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm hirr
  have hne : P ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at h
    omega
  exact hp.isMaximal hne

end Conjectures.Goldbach.AntOkNormTwoSplitIndexFourAux

theorem Conjectures.Goldbach.AntOkNormTwoSplitIndexFour : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (P Q : Ideal (NumberField.RingOfIntegers K)),
    P.absNorm = 2 → Q.absNorm = 2 → P ≠ Q →
    (P ⊓ Q).absNorm = 4 ∧
      ∀ p q : NumberField.RingOfIntegers K,
        Prime p → Prime q → p ∉ P → p ∉ Q → q ∉ P → q ∉ Q → p + q ∈ P ⊓ Q) := by
  intro K _ _ P Q hP hQ hne
  have hsup : P ⊔ Q = ⊤ := Ideal.IsMaximal.coprime_of_ne (Conjectures.Goldbach.AntOkNormTwoSplitIndexFourAux.maxi P hP) (Conjectures.Goldbach.AntOkNormTwoSplitIndexFourAux.maxi Q hQ) hne
  have hcop : IsCoprime P Q := Ideal.isCoprime_iff_sup_eq.mpr hsup
  have hinf : P ⊓ Q = P * Q := by
    first
      | exact (Ideal.mul_eq_inf_of_coprime hsup).symm
      | exact Ideal.inf_eq_mul_of_coprime hsup
      | exact (Ideal.mul_eq_inf_of_isCoprime hcop).symm
  refine ⟨?_, ?_⟩
  · calc (P ⊓ Q).absNorm = (P * Q).absNorm := by rw [hinf]
      _ = P.absNorm * Q.absNorm := map_mul _ _ _
      _ = 4 := by rw [hP, hQ]
  · intro p q _ _ hpP hpQ hqP hqQ
    exact Ideal.mem_inf.mpr ⟨Conjectures.Goldbach.AntOkNormTwoSplitIndexFourAux.sum2 P hP p q hpP hqP, Conjectures.Goldbach.AntOkNormTwoSplitIndexFourAux.sum2 Q hQ p q hpQ hqQ⟩
