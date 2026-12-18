import Mathlib

theorem Conjectures.Goldbach.Gs03JumpLocality : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      ∀ X Y : Finset ℕ, J X Y →
        ∃ a ∈ I, ∃ b ∈ I, ∃ c ∈ I, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
          X \ Y = {a,b} ∧ Y \ X = {c}) := by
  classical
  intro d hd I J X Y h
  obtain ⟨i, hi, s, hs, h⟩ := h
  let j := (i+s) % d
  let z := (j+s) % d
  change i ∈ X ∧ j ∈ X ∧ z ∉ X ∧ Y = insert z ((X.erase i).erase j) at h
  obtain ⟨hx, hy, hz, rfl⟩ := h
  have hij : i ≠ j := by
    have hi' := Finset.mem_range.mp hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    unfold j
    by_cases hlt : i+s < d
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hjz : j ≠ z := fun e => hz (e ▸ hy)
  have hzi : z ≠ i := fun e => hz (e.symm ▸ hx)
  refine ⟨i, hi, j, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
    z, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hij, hjz, hzi, ?_, ?_⟩
  all_goals
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    grind
