import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff

theorem Conjectures.Goldbach.Gs03ReverseComplement : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      ∀ X Y : Finset ℕ, X ⊆ I → J X Y → J (I \ Y) (I \ X)) := by
  intro d hd I J X Y hX h
  obtain ⟨i, hi, s, hs, hmove⟩ := h
  let j := (i+s) % d
  let z := (j+s) % d
  change i ∈ X ∧ j ∈ X ∧ z ∉ X ∧ Y = insert z ((X.erase i).erase j) at hmove
  obtain ⟨hx, hy, hz, rfl⟩ := hmove
  have hj : j ∈ I := hX hy
  have hzi : z ∈ I := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hiz : i ≠ z := fun e => hz (e ▸ hx)
  have hjz : j ≠ z := fun e => hz (e ▸ hy)
  refine ⟨i, hi, s, hs, Finset.mem_sdiff.mpr ⟨hi, ?_⟩,
    Finset.mem_sdiff.mpr ⟨hj, ?_⟩, ?_, ?_⟩
  · simp [hiz]
  · change j ∉ insert z ((X.erase i).erase j)
    simp [hjz]
  · exact fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self _ _)
  · apply Finset.ext
    intro k
    change k ∈ I \ X ↔ k ∈ insert z (((I \ insert z ((X.erase i).erase j)).erase i).erase j)
    by_cases ki : k = i
    · subst k
      simp [hx, hiz]
    by_cases kj : k = j
    · subst k
      simp [hy, hjz]
    by_cases kz : k = z
    · subst k
      simp [hz, hzi]
    simp [ki, kj, kz]
