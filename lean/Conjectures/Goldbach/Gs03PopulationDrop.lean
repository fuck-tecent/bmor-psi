import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

theorem Conjectures.Goldbach.Gs03PopulationDrop : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      ∀ X Y : Finset ℕ, J X Y → Y.card+1=X.card) := by
  intro d _ I J X Y h
  obtain ⟨i, _, s, _, hi, hj, hz, rfl⟩ := h
  have hne : (i+s) % d ≠ i := by
    intro e
    apply hz
    rw [e]
    exact hj
  have hj' := Finset.mem_erase.mpr ⟨hne, hj⟩
  rw [Finset.card_insert_of_notMem, Finset.card_erase_add_one hj',
    Finset.card_erase_add_one hi]
  exact fun hm => hz (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
