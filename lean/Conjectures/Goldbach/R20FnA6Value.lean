import Mathlib

theorem Conjectures.Goldbach.R20FnA6Value : (by
    classical
    exact (∑ d ∈ (6 : ℕ).divisors, (((Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p) ×ˢ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p)).filter
          (fun pq => pq.1 + pq.2 = d)).card) = 1 ∧
      (∑ d ∈ (10 : ℕ).divisors, (((Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p) ×ˢ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p)).filter
          (fun pq => pq.1 + pq.2 = d)).card) = 3 ∧
      (∑ d ∈ (12 : ℕ).divisors, (((Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p) ×ˢ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p)).filter
          (fun pq => pq.1 + pq.2 = d)).card) = 3) := by
  decide
