import Mathlib

theorem Conjectures.Goldbach.AcantRomanovS02 : (by
  classical
  exact ∀ n p : ℕ, Odd n → p.Prime → n=p+1 → n=3) := by
  intro n p hn hp h
  rcases hn with ⟨a, ha⟩
  have hp_even : Even p := by
    refine ⟨a, ?_⟩
    omega
  have hp2 : p = 2 := hp.even_iff.mp hp_even
  omega
