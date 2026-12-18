import Mathlib

theorem Conjectures.Goldbach.Gs03SupportClosure : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      ∀ X Y : Finset ℕ, X ⊆ I → Relation.ReflTransGen J X Y → Y ⊆ I) := by
  intro d hd I J X Y hX h
  induction h with
  | refl => exact hX
  | tail _ step ih =>
    rcases step with ⟨i, _, s, _, _, _, _, rfl⟩
    apply Finset.insert_subset
    · exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · exact Finset.Subset.trans (Finset.erase_subset _ _)
        (Finset.Subset.trans (Finset.erase_subset _ _) ih)
