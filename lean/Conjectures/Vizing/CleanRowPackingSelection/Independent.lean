import Mathlib

open Finset

namespace CleanRow

theorem half_cover {V : Type} [Fintype V] (G : SimpleGraph V) (M : Finset V)
    (h : ∀ x ∈ M, ∃ y ∈ M, G.Adj x y) :
    ∃ B : Finset V, (∀ x ∈ M, ∃ y ∈ B, y = x ∨ G.Adj y x) ∧ 2 * B.card ≤ M.card := by
  classical
  let candidates := M.powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V))
  have hnonempty : candidates.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    simp [SimpleGraph.isIndepSet_iff]
  obtain ⟨I,hI,hmax⟩ := exists_max_image candidates Finset.card hnonempty
  obtain ⟨hsub, hind⟩ := mem_filter.mp hI
  have hIM : I ⊆ M := mem_powerset.mp hsub
  have hcoverI : ∀ x ∈ M, ∃ y ∈ I, y = x ∨ G.Adj y x := by
    intro x hx
    by_cases hxI : x ∈ I
    · exact ⟨x,hxI,Or.inl rfl⟩
    by_contra he
    have hn : ∀ y ∈ I, ¬ G.Adj y x := fun y hy adj => he ⟨y,hy,Or.inr adj⟩
    have hins : G.IsIndepSet ((insert x I : Finset V) : Set V) := by
      rw [coe_insert, SimpleGraph.isIndepSet_iff]
      apply hind.insert
      intro y hy _
      exact ⟨fun adj => hn y hy adj.symm, hn y hy⟩
    have hnew : insert x I ∈ candidates :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hIM),hins⟩
    have hc := hmax _ hnew
    rw [card_insert_of_notMem hxI] at hc
    omega
  have hcoverRest : ∀ x ∈ M, ∃ y ∈ M \ I, y = x ∨ G.Adj y x := by
    intro x hx
    by_cases hxI : x ∈ I
    · obtain ⟨y,hy,hadj⟩ := h x hx
      have hyI : y ∉ I := fun hyI => hind hxI hyI hadj.ne hadj
      exact ⟨y,mem_sdiff.mpr ⟨hy,hyI⟩,Or.inr hadj.symm⟩
    · exact ⟨x,mem_sdiff.mpr ⟨hx,hxI⟩,Or.inl rfl⟩
  have hc := card_sdiff_add_card_eq_card hIM
  by_cases hsmall : 2 * I.card ≤ M.card
  · exact ⟨I,hcoverI,hsmall⟩
  · exact ⟨M \ I,hcoverRest,by omega⟩

end CleanRow
