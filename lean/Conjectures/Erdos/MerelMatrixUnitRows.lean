import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi

theorem Conjectures.Erdos.MerelMatrixUnitRows : (∀ (m : ℕ) [NeZero m] (V : Type) [AddCommGroup V] (L : AddSubgroup (Fin m → V)), (∀ x ∈ L, ∀ i j : Fin m, Pi.single i (x j) ∈ L) → ∃ N : AddSubgroup V, L = AddSubgroup.pi Set.univ (fun _ => N)) := by
  intro m hm V hV L hL
  refine ⟨L.map (Pi.evalAddMonoidHom (fun _ : Fin m => V) 0), ?_⟩
  ext x
  simp only [AddSubgroup.mem_pi, Set.mem_univ, forall_const, AddSubgroup.mem_map,
    Pi.evalAddMonoidHom_apply]
  constructor
  · intro hx i
    refine ⟨Pi.single 0 (x i), hL x hx 0 i, ?_⟩
    simp
  · intro hx
    have hsingle : ∀ i : Fin m, Pi.single i (x i) ∈ L := by
      intro i
      rcases hx i with ⟨y, hy, hy0⟩
      rw [← hy0]
      exact hL y hy i 0
    have hsum : (∑ i : Fin m, Pi.single i (x i)) = x := Finset.univ_sum_single x
    rw [← hsum]
    have hmem : ∀ s : Finset (Fin m), (∑ i ∈ s, Pi.single i (x i)) ∈ L := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simpa using L.zero_mem
      · intro a t ha ht
        rw [Finset.sum_insert ha]
        exact L.add_mem (hsingle a) ht
    exact hmem Finset.univ
