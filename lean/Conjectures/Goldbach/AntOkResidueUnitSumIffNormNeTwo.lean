import Mathlib

namespace okrAux

lemma key (K : Type) [Field K] [NumberField K] (P : Ideal (NumberField.RingOfIntegers K))
    (hP : P.IsPrime) (hne : P ≠ ⊥) :
    ((∀ a : NumberField.RingOfIntegers K ⧸ P,
        ∃ u v : NumberField.RingOfIntegers K ⧸ P, IsUnit u ∧ IsUnit v ∧ u + v = a) ↔
      P.absNorm ≠ 2) := by
  have hmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hne hP
  let _ := Ideal.Quotient.field P
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ P) = Ideal.absNorm P :=
    (Ideal.absNorm_eq_natCard P).symm
  have h0 : Ideal.absNorm P ≠ 0 := fun h => hne (Ideal.absNorm_eq_zero_iff.mp h)
  have hfin : Finite (NumberField.RingOfIntegers K ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact h0)
  have hunits : Nat.card (NumberField.RingOfIntegers K ⧸ P)ˣ = Ideal.absNorm P - 1 := by
    rw [Nat.card_units, hcard]
  have h1 : Ideal.absNorm P ≠ 1 := fun h =>
    hP.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  constructor
  · intro h h2
    obtain ⟨u, v, hu, hv, huv⟩ := h 1
    have hs : Subsingleton (NumberField.RingOfIntegers K ⧸ P)ˣ := by
      rw [← Finite.card_le_one_iff_subsingleton, hunits, h2]
    have hu1 : u = 1 := by
      have := Subsingleton.elim hu.unit 1
      simpa using congrArg Units.val this
    have hv1 : v = 1 := by
      have := Subsingleton.elim hv.unit 1
      simpa using congrArg Units.val this
    rw [hu1, hv1] at huv
    have : (1 : NumberField.RingOfIntegers K ⧸ P) = 0 := by
      have := congrArg (fun x => x - 1) huv
      simp at this
    exact one_ne_zero this
  · intro h2 a
    by_cases ha : a = 0
    · refine ⟨1, -1, isUnit_one, isUnit_one.neg, ?_⟩
      rw [ha]; ring
    · have hnt : Nontrivial (NumberField.RingOfIntegers K ⧸ P)ˣ := by
        rw [← Finite.one_lt_card_iff_nontrivial, hunits]
        omega
      obtain ⟨w, hw⟩ := exists_ne (IsUnit.mk0 a ha).unit
      refine ⟨(w : NumberField.RingOfIntegers K ⧸ P), a - w, w.isUnit, ?_, by ring⟩
      refine IsUnit.mk0 _ ?_
      intro hz
      apply hw
      ext
      simp only [IsUnit.unit_spec]
      exact (sub_eq_zero.mp hz).symm

end okrAux

open okrAux in
theorem Conjectures.Goldbach.AntOkResidueUnitSumIffNormNeTwo : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)),
    P.IsPrime → P ≠ ⊥ →
    ((∀ a : NumberField.RingOfIntegers K ⧸ P,
        ∃ u v : NumberField.RingOfIntegers K ⧸ P, IsUnit u ∧ IsUnit v ∧ u + v = a) ↔
      P.absNorm ≠ 2)) := by
  intro K _ _ P hP hne
  exact key K P hP hne
