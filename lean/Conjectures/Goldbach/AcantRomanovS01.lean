import Mathlib

theorem Conjectures.Goldbach.AcantRomanovS01 : (by
  classical
  exact ∀ n p k : ℕ, Even n → p.Prime → 1 ≤ k → n=p+2^k → n=2+2^k) := by
  intro n p k hn hp hk h
  have hk0 : k ≠ 0 := by omega
  have h2k_even : Even (2 ^ k) := even_two.pow_of_ne_zero hk0
  rcases hn with ⟨a, rfl⟩
  rcases h2k_even with ⟨b, hb⟩
  have hp_even : Even p := by
    refine ⟨a - b, ?_⟩
    omega
  have hp2 : p = 2 := hp.even_iff.mp hp_even
  rw [hp2] at h
  exact h
