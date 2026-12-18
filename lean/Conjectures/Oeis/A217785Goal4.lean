import Conjectures.Oeis.A217785Goal4.Part009

/-
Copyright 2026 The Formal Conjectures Authors and original contributors.
Licensed under the Apache License, Version 2.0.
Adapted from Lee Pavelich, leepavelich/open-math-agents,
commit e18c3b364283b74d3768903f39def3c1bfc17189.
-/

theorem Conjectures.Oeis.A217785Goal4 : (by
  classical
  exact
    let polyS (n : ℕ) : Polynomial ℤ :=
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (k + 1 : ℤ) * Polynomial.X ^ k
    ∀ n : ℕ, 1 ≤ n → Iff (∀ p : ℕ, p.Prime → ¬ Irreducible (Polynomial.map (Int.castRingHom (ZMod p)) (polyS n))) (
          ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1))) := by
  exact SunSolved.conjecture_four
