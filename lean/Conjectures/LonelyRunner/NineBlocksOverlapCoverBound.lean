import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

theorem Conjectures.LonelyRunner.NineBlocksOverlapCoverBound : (by
  classical
  exact
    ∀ (U : Finset (ZMod 443)) (A : Fin 9 → Finset (ZMod 443))
        (j : Fin 9 → Fin 13) (w : Fin 13 → ℕ) (h : ℕ),
      U.card ≤ 129 → Function.Injective j →
      (∀ i, (A i).card = 43) → (∀ i, w (j i) ≤ (U ∩ A i).card) →
      (U ∪ Finset.univ.biUnion A).card + (129 - U.card) + 9 * h ≤
        516 + ∑ k, (h - w k)) := by
  classical
  intro U A j w h hu hj ha hw
  let B := fun i => A i \ U
  have sub : U ∪ Finset.univ.biUnion A ⊆ U ∪ Finset.univ.biUnion B := by
    intro x hx
    by_cases hxu : x ∈ U
    · exact Finset.mem_union.mpr (.inl hxu)
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hx).resolve_left hxu)
    exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_sdiff.mpr ⟨hxi, hxu⟩⟩))
  have cover : (U ∪ Finset.univ.biUnion A).card ≤ U.card + ∑ i, (B i).card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have each (i : Fin 9) : (B i).card + h ≤ 43 + (h - w (j i)) := by
    have hc := Finset.card_sdiff_add_card_inter (A i) U
    rw [Finset.inter_comm, ha i] at hc
    unfold B
    have := hw i
    omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hs
  have ht : (∑ i, (h - w (j i))) ≤ ∑ k, (h - w k) := by
    have he : (∑ k ∈ Finset.univ.image j, (h - w k)) = ∑ i, (h - w (j i)) :=
      Finset.sum_image hj.injOn
    rw [← he]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega
