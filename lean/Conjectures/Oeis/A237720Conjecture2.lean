import Main
import Conjectures.Oeis.A237720Conjecture2.Assemble

-- A237720, second conjecture. Statement by The Formal Conjectures Authors (Apache-2.0).
-- https://oeis.org/A237720
-- Uses the verified RH module and the A237720C1 interval method of @zhilizeng6648.
-- We reserve small prime powers in the global non-prime sum, allowing
-- any one prime to be excluded in the short interval estimate.
-- A separate two-witness certificate handles the finite initial range.

theorem Conjectures.Oeis.A237720Conjecture2 : (by
  classical
  exact
    let a (n : ℕ) : ℕ :=
      ∑ p ∈ Finset.Icc 1 ((n + 1) / 2),
        if p.Prime ∧ (Nat.sqrt (n - p)).Prime then 1 else 0
    ∀ (n : ℕ), a n = 1 ↔ n = 6 ∨ n = 23 ∨ n = 24 ∨ (111 ≤ n ∧ n ≤ 120)) := by
  exact Fish237.classification riemannHypothesis
