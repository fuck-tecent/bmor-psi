import Mathlib

theorem Conjectures.Goldbach.Gs03BinaryPositionClass : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      ∀ w : ℕ → ZMod 2, (∀ i ∈ I, w i+w ((i+1) % d)=w ((i+2) % d)) →
        ∀ X Y : Finset ℕ, X ⊆ I → Relation.ReflTransGen J X Y →
          (∑ i ∈ X, w i) = ∑ i ∈ Y, w i) := by
  classical
  intro d hd I J w hw X Y _ path
  have back (a : ℕ) (ha : a < d) : ((a + (d-1)) % d + 1) % d = a := by
    rw [Nat.mod_add_mod, show a + (d-1) + 1 = a + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  induction path with
  | refl => rfl
  | @tail A B _ move ih =>
    refine ih.trans ?_
    obtain ⟨i, hi, s, hs, hiA, hjA, hzA, rfl⟩ := move
    let j := (i+s) % d
    let z := (j+s) % d
    have hji : j ≠ i := by
      intro e
      apply hzA
      change (j+s) % d ∈ A
      rw [e]
      exact hjA
    have hj' : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hji, hjA⟩
    have hz' : z ∉ (A.erase i).erase j :=
      fun h => hzA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have step : w i + w j = w z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with h | h
      · unfold z j
        rw [h, Nat.mod_add_mod]
        exact hw i hi
      · have hj : (j+1) % d = i := by
          unfold j
          rw [h]
          exact back i (Finset.mem_range.mp hi)
        have hz : (z+1) % d = j := by
          unfold z
          rw [h]
          exact back j (Nat.mod_lt _ (by omega))
        have eq := hw z (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
        rw [show (z+2) % d = i by
              change (z+1+1) % d = i
              rw [← Nat.mod_add_mod, hz, hj], hz] at eq
        have twice : ∀ a : ZMod 2, a+a = 0 := by decide
        rw [← eq, add_assoc, twice, add_zero]
    rw [Finset.sum_insert hz', ← Finset.add_sum_erase A w hiA,
      ← Finset.add_sum_erase (A.erase i) w hj', ← add_assoc, step]
