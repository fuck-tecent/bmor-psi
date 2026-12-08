import Conjectures.Goldbach.R20FnCyclotomicDividesIff

theorem Conjectures.Goldbach.R20FnCyclotomicNotDividesN6 : (by
    classical
    exact ¬ (Polynomial.cyclotomic 6 ℤ) ∣ (∑ k ∈ Finset.range 6,
        (∑ n ∈ Finset.Icc 1 (6 - 1),
          Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
            (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2)) := by
  classical
  intro h
  exact ((Conjectures.Goldbach.R20FnCyclotomicDividesIff 6 (by omega)).mp h)
    ⟨3, 3, by decide, ⟨1, rfl⟩, by decide, ⟨1, rfl⟩, rfl⟩
