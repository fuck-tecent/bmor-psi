import Mathlib.NumberTheory.Bertrand

theorem Conjectures.Goldbach.R32GNoIsolated : (by
    classical
    exact ∀ n : ℕ, 4 ≤ n → ∀ v : ℕ, v ∈ Finset.Icc 1 n →
      ∃ j : ℕ, j ∈ Finset.Icc 1 n ∧ j ≠ v ∧ (v + j).Prime) := by
  intro n hn v hv
  obtain ⟨hvpos, hvn⟩ := Finset.mem_Icc.mp hv
  by_cases hvone : v = 1
  · subst v
    exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by omega⟩, by decide, by decide⟩
  obtain ⟨p, hp, hvp, hpbound⟩ := Nat.exists_prime_lt_and_le_two_mul v (by omega)
  have hne : p ≠ 2 * v := by
    rintro rfl
    exact (Nat.not_prime_mul (by decide) hvone) hp
  refine ⟨p - v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
  rwa [show v + (p - v) = p by omega]
