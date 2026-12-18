import Mathlib

theorem Conjectures.Goldbach.Gs03ImmobilityTest : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      ∀ X : Finset ℕ, X ⊆ I →
        ((¬ ∃ Y, J X Y) ↔ X=I ∨ ∀ i ∈ X, (i+1) % d ∉ X)) := by
  classical
  intro d hd I J X hX
  have pos : 0 < d := by omega
  constructor
  · intro h
    by_cases ha : ∀ i ∈ X, (i+1) % d ∉ X
    · exact Or.inr ha
    left
    push Not at ha
    obtain ⟨i, hi, hj⟩ := ha
    have ilt := Finset.mem_range.mp (hX hi)
    have pairs (n : ℕ) : (i+n) % d ∈ X ∧ ((i+n) % d + 1) % d ∈ X := by
      induction n with
      | zero => simpa [Nat.mod_eq_of_lt ilt] using And.intro hi hj
      | succ n ih =>
        rw [← Nat.add_assoc, ← Nat.mod_add_mod]
        refine ⟨ih.2, ?_⟩
        by_contra hz
        exact h ⟨_, _, hX ih.1, 1, by simp, ih.1, ih.2, hz, rfl⟩
    apply Finset.Subset.antisymm hX
    intro k hk
    have kl := Finset.mem_range.mp hk
    have he : i + (k+d-i) = k+d := by omega
    simpa only [he, Nat.add_mod_right, Nat.mod_eq_of_lt kl] using (pairs (k+d-i)).1
  · rintro h ⟨Y, i, hi, s, hs, hx, hy, hz, _⟩
    rcases h with hall | ha
    · apply hz
      rw [hall]
      exact Finset.mem_range.mpr (Nat.mod_lt _ pos)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ha i hx hy
    · have ilt := Finset.mem_range.mp hi
      apply ha _ hy
      rw [Nat.mod_add_mod, Nat.add_assoc, show d-1+1 = d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ilt]
      exact hx
