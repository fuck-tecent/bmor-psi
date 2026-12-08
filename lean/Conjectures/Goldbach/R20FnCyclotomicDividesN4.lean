import Conjectures.Goldbach.R20FnCyclotomicDividesIff

theorem Conjectures.Goldbach.R20FnCyclotomicDividesN4 : (by
    classical
    exact (Polynomial.cyclotomic 4 ℤ) ∣ (∑ k ∈ Finset.range 4,
        (∑ n ∈ Finset.Icc 1 (4 - 1),
          Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
            (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2)) := by
  classical
  refine (Conjectures.Goldbach.R20FnCyclotomicDividesIff 4 (by omega)).mpr ?_
  rintro ⟨p, q, hp, ⟨a, rfl⟩, hq, ⟨b, rfl⟩, hpq⟩
  have hp2 : 2 ≤ 2 * a + 1 := hp.two_le
  have hq2 : 2 ≤ 2 * b + 1 := hq.two_le
  omega
