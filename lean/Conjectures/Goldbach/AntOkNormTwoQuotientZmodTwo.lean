import Mathlib

namespace okzAux

lemma card_quot {K : Type} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) (hP : Ideal.absNorm P = 2) :
    Nat.card (NumberField.RingOfIntegers K ⧸ P) = 2 := by
  have hne : P ≠ ⊥ := by
    intro h; rw [h] at hP; simp at hP
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot hne, hP]

end okzAux

theorem Conjectures.Goldbach.AntOkNormTwoQuotientZmodTwo : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)),
    P.absNorm = 2 →
    Nonempty ((NumberField.RingOfIntegers K ⧸ P) ≃+* ZMod 2)) := by
  intro K _ _ P hP
  have hc := okzAux.card_quot P hP
  haveI : Finite (NumberField.RingOfIntegers K ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  letI := Fintype.ofFinite (NumberField.RingOfIntegers K ⧸ P)
  have hf : Fintype.card (NumberField.RingOfIntegers K ⧸ P) = 2 := by
    rw [Fintype.card_eq_nat_card, hc]
  exact ⟨(ZMod.ringEquivOfPrime _ Nat.prime_two hf).symm⟩
