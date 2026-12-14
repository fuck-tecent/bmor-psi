import Mathlib
import Main
import Conjectures.Goldbach.Anon12Density.Asymptotic

theorem Conjectures.Goldbach.Anon12Density : (by
  classical
  exact
    let F := fun p : ℕ => Nat.Prime p ∧ ∃ l m : ℕ, Nat.Prime l ∧ p = l^2+m^2
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun X : ℕ => (((Finset.Icc 1 X).filter F).card : ℝ) * (Real.log X)^2 / X) Filter.atTop (nhds c)) := by
  obtain ⟨b, hb, h⟩ := FouvryIwaniec1997.Density.exists_prime_sum_limit
  exact FouvryIwaniec1997.Density.anon12_of_primeSum hb h
