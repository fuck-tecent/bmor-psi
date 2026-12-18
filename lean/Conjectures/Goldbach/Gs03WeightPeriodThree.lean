import Mathlib

theorem Conjectures.Goldbach.Gs03WeightPeriodThree : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      ∀ w : ℕ → ZMod 2, (∀ i ∈ I, w i+w ((i+1) % d)=w ((i+2) % d)) →
        ∀ i ∈ I, w ((i+3) % d) = w i) := by
  intro d hd I J w h i hi
  have hj : (i+1) % d ∈ I := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have step := h _ hj
  rw [Nat.mod_add_mod, Nat.mod_add_mod] at step
  have cancel : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [← step, ← h i hi, add_left_comm, cancel, add_zero]
