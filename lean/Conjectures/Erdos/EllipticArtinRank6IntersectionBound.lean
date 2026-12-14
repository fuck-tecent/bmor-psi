import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Defs

theorem Conjectures.Erdos.EllipticArtinRank6IntersectionBound : ((∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (d : ℕ) (U W : Submodule K V), Module.finrank K V = d →
  let m := Module.finrank K ↥(U ⊓ W)
  let n := Module.finrank K U + Module.finrank K W
  n ≤ d + m ∧ (d = 6 → m ≤ 2 → n ≤ 8) ∧ (d = 7 → m ≤ 2 → n ≤ 9)) ∧
(∀ (K : Type) [Field K] (d k : ℕ) (t : Fin k → K),
  1 ≤ d → k ≤ d → Function.Injective t →
  let v := fun (i : Fin k) (j : Fin d) => t i ^ j.val
  LinearIndependent K v ∧ Module.finrank K (Submodule.span K (Set.range v)) = k) ∧
(let cover := fun (p m : ℕ) =>
   (∀ a b c : ℕ, a + b ≤ p → a + c ≤ p → b + c ≤ p → a + b + c ≤ m) ∧
   (∀ (α : Type) [DecidableEq α] (S A B C : Finset α),
     m + 1 ≤ S.card → A ⊆ S → B ⊆ S → C ⊆ S →
     A.card + B.card ≤ p → A.card + C.card ≤ p → B.card + C.card ≤ p →
     ∃ x ∈ S, x ∉ A ∪ B ∪ C)
 cover 8 12 ∧ cover 9 13)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ _ d U W hd m n
    have hm : n ≤ d + m := by
      unfold n m
      rw [← Submodule.finrank_sup_add_finrank_inf_eq, ← hd]
      exact Nat.add_le_add (Submodule.finrank_le _) le_rfl
    exact ⟨hm, by omega, by omega⟩
  · intro K _ d k t _ hkd ht v
    have hv : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have ez : c = 0 := by
        apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ht
        intro j
        have hj := congrFun hc (Fin.castLE hkd j)
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
          Fin.val_castLE] using hj
      exact congrFun ez i
    exact ⟨hv, by simpa using finrank_span_eq_card hv⟩
  · intro cover
    have h (p m : ℕ) (hmp : 3 * p ≤ 2 * m + 1) : cover p m := by
      refine ⟨by intros; omega, ?_⟩
      intro α _ S A B C hs _ _ _ hab hac hbc
      by_contra hnot
      have sub : S ⊆ A ∪ B ∪ C := by
        intro x hx
        by_contra hn
        exact hnot ⟨x, hx, hn⟩
      have h1 := Finset.card_le_card sub
      have h2 := Finset.card_union_le (A ∪ B) C
      have h3 := Finset.card_union_le A B
      omega
    exact ⟨h 8 12 (by decide), h 9 13 (by decide)⟩
