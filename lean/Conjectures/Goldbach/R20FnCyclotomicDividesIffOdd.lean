import Conjectures.Goldbach.R20FnCyclotomicDividesIff

theorem Conjectures.Goldbach.R20FnCyclotomicDividesIffOdd : (by
    classical
    exact ∀ (N : ℕ), 1 ≤ N → Odd N → (Polynomial.cyclotomic N ℤ) ∣ (∑ k ∈ Finset.range N,
        (∑ n ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
            (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2)) := by
  classical
  intro N hN hOdd
  refine (Conjectures.Goldbach.R20FnCyclotomicDividesIff N hN).mpr ?_
  rintro ⟨p, q, _, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hpq⟩
  rcases hOdd with ⟨c, rfl⟩
  omega
