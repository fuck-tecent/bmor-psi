import Mathlib

theorem Conjectures.Goldbach.FctGap : (by
  classical
  exact
    ∀ i j k : ℕ, 2 ≤ i → i ≤ j → j ≤ k → i*j+j*k+i*k < i*j*k →
    (i,j,k) ≠ (2,3,7) → 24*(i*j+j*k+i*k) ≤ 23*i*j*k) := by
  intro i j k hi hij hjk h he
  by_cases h2 : i = 2
  · subst i
    have hj : 3 ≤ j := by
      by_contra! h0
      have : j = 2 := by omega
      subst j
      omega
    by_cases h3 : j = 3
    · subst j
      have hk : 8 ≤ k := by
        have h7 : k ≠ 7 := fun e => he (by rw [e])
        omega
      omega
    have hk : 5 ≤ k := by
      by_contra! h0
      have e : j = 4 := by omega
      subst j
      omega
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j by omega)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega
  have hk : 4 ≤ k := by
    by_contra! h0
    have e : i = 3 := by omega
    have f : j = 3 := by omega
    subst i j
    omega
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
  ring_nf
  omega
