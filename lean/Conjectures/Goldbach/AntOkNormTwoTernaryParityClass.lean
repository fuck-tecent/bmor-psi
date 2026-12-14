import Mathlib

namespace oktAux

lemma card_quot {K : Type} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) (hP : Ideal.absNorm P = 2) :
    Nat.card (NumberField.RingOfIntegers K ⧸ P) = 2 := by
  have hne : P ≠ ⊥ := by
    intro h; rw [h] at hP; simp at hP
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot hne, hP]

lemma equiv_of {K : Type} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) (hP : Ideal.absNorm P = 2) :
    Nonempty ((NumberField.RingOfIntegers K ⧸ P) ≃+* ZMod 2) := by
  have hc := card_quot P hP
  have : Finite (NumberField.RingOfIntegers K ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  let _ := Fintype.ofFinite (NumberField.RingOfIntegers K ⧸ P)
  have hf : Fintype.card (NumberField.RingOfIntegers K ⧸ P) = 2 := by
    rw [Fintype.card_eq_nat_card, hc]
  exact ⟨(ZMod.ringEquivOfPrime _ Nat.prime_two hf).symm⟩

lemma zmod2 (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  revert x h; decide

lemma img_one {K : Type} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K))
    (e : (NumberField.RingOfIntegers K ⧸ P) ≃+* ZMod 2)
    (x : NumberField.RingOfIntegers K) (hx : x ∉ P) :
    e (Ideal.Quotient.mk P x) = 1 := by
  apply zmod2
  intro h
  apply hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (map_eq_zero_iff e e.injective).mp h

end oktAux

theorem Conjectures.Goldbach.AntOkNormTwoTernaryParityClass : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K))
    (p q r : NumberField.RingOfIntegers K),
    P.absNorm = 2 → Prime p → Prime q → Prime r →
    p ∉ P → q ∉ P → r ∉ P → p + q + r ∉ P) := by
  intro K _ _ P p q r hP _ _ _ hp hq hr hmem
  obtain ⟨e⟩ := oktAux.equiv_of P hP
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hmem
  have h := congrArg e hmem
  rw [map_add, map_add, map_add, map_add, oktAux.img_one P e p hp,
    oktAux.img_one P e q hq, oktAux.img_one P e r hr, map_zero] at h
  exact absurd h (by decide)
