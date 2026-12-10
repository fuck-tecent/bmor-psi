import Mathlib

theorem Conjectures.Goldbach.R32SdSqCard :
    by
    classical
    exact ∀ n : ℕ, ((Finset.range (n + 1)).filter (fun k : ℕ => k ^ 2 ≤ n)).card =
      Nat.sqrt n + 1 := by
  intro n
  have key : (Finset.range (n + 1)).filter (fun k : ℕ => k ^ 2 ≤ n) = Finset.range (Nat.sqrt n + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, hk⟩
      have h1 : k * k ≤ n := by simpa [pow_two] using hk
      have := Nat.le_sqrt.mpr h1
      omega
    · intro hk
      have h1 : k * k ≤ n := Nat.le_sqrt.mp (by omega)
      have h2 := Nat.le_mul_self k
      exact ⟨by omega, by simpa [pow_two] using h1⟩
  rw [key, Finset.card_range]
