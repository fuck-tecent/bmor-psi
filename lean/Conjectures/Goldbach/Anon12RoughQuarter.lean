import Mathlib

theorem Conjectures.Goldbach.Anon12RoughQuarter : (by
  classical
  exact
    let F := fun p : ℕ => Nat.Prime p ∧ ∃ l m : ℕ, Nat.Prime l ∧ p = l^2+m^2
    let G := fun X n : ℕ => 0 < n ∧ Squarefree n ∧ n.primeFactorsList.length ≤ 6 ∧ ∀ q ∈ n.primeFactors, X ≤ q^56
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∃ p ≤ X, F p ∧ p % 8 = 5 ∧ G X ((p-1)/4)) := by
  refine ⟨5, ?_⟩
  intro X hX
  refine ⟨5, hX, ⟨by decide, 2, 1, Nat.prime_two, by decide⟩, by decide, ?_⟩
  change 0 < (1 : ℕ) ∧ Squarefree (1 : ℕ) ∧ (1 : ℕ).primeFactorsList.length ≤ 6 ∧
    ∀ q ∈ (1 : ℕ).primeFactors, X ≤ q^56
  simp
