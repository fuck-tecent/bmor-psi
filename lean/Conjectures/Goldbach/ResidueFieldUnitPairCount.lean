import Mathlib

private lemma addCommGroup_nonzero_pair_card {G : Type*} [AddCommGroup G] [DecidableEq G] (a : G) :
    Nat.card { pq : G × G // pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ pq.1 + pq.2 = a } =
      if a = 0 then Nat.card G - 1 else Nat.card G - 2 := by
  classical
  let e : { x : G // x ≠ 0 ∧ x ≠ a } ≃ { pq : G × G // pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ pq.1 + pq.2 = a } :=
    { toFun := fun x => ⟨(x.1, a - x.1), x.2.1, sub_ne_zero.mpr x.2.2.symm, add_sub_cancel _ _⟩
      invFun := fun pq => ⟨pq.1.1, pq.2.1, fun h => pq.2.2.1 (by
        have hsum := pq.2.2.2
        rw [h, add_eq_left] at hsum
        exact hsum)⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun pq => by
        ext
        · rfl
        · dsimp
          exact (eq_sub_of_add_eq' pq.2.2.2).symm }
  rw [← Nat.card_congr e]
  rcases finite_or_infinite G with hfin | hinf
  · have := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcard : Fintype.card { x : G // x ≠ 0 ∧ x ≠ a } =
        (Finset.univ \ ({0, a} : Finset G)).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp [not_or]
    rw [hcard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    split_ifs with ha
    · subst ha
      simp
    · rw [Finset.card_pair (Ne.symm ha)]
  · have hinf_sub : Infinite { x : G // x ≠ 0 ∧ x ≠ a } := by
      have hset : ({x : G | x ≠ 0 ∧ x ≠ a} : Set G) = Set.univ \ {0, a} := by
        ext x
        simp [not_or]
      have hsinf : ({x : G | x ≠ 0 ∧ x ≠ a} : Set G).Infinite := by
        rw [hset]
        exact Set.infinite_univ.sdiff (Set.toFinite _)
      exact hsinf.to_subtype
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]
    split_ifs <;> rfl

theorem Conjectures.Goldbach.ResidueFieldUnitPairCount : (by
    classical
    exact ∀ (K : Type) [Field K] [NumberField K]
      (P : Ideal (NumberField.RingOfIntegers K)) [hP : P.IsPrime]
      (a : NumberField.RingOfIntegers K ⧸ P),
      Nat.card { pq : (NumberField.RingOfIntegers K ⧸ P) ×
          (NumberField.RingOfIntegers K ⧸ P) //
        pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ pq.1 + pq.2 = a } =
        if a = 0 then Nat.card (NumberField.RingOfIntegers K ⧸ P) - 1
        else Nat.card (NumberField.RingOfIntegers K ⧸ P) - 2) := by
  classical
  intro K _ _ P _ a
  exact addCommGroup_nonzero_pair_card a
