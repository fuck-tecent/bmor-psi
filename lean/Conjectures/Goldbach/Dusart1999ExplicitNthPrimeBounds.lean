import Mathlib
import Conjectures.Goldbach.Dusart1999ExplicitNthPrimeBounds.SmallRange
import Conjectures.Goldbach.Dusart1999ExplicitNthPrimeBounds.SieveCert
import Conjectures.Goldbach.Dusart1999ExplicitNthPrimeBounds.Analytic

/-!
# Rosser–Schoenfeld (1962) / Dusart (1999) Explicit n-th Prime Bounds

Proves that for every integer `n ≥ 6`, the `n`-th prime `p_n = Nat.nth Nat.Prime (n - 1)`
satisfies:
`n * (log n + log (log n) - 1) < p_n < n * (log n + log (log n))`.

Reuses verified community modules:
- `Conjectures.Goldbach.RhSchoenfeldPiAssembly` (with `Main`'s `LFunction_ne_zero_of_half_lt_re`,
  plus the SWAR bitmask sieve pattern for the finite-range one-sided upper bound on `π(x)`)
- `Conjectures.Goldbach.MertensSmallRangeCert` (`MertensGamma.gamma_bounds`)
-/

theorem Conjectures.Goldbach.Dusart1999ExplicitNthPrimeBounds : (letI := Classical.propDecidable;
∀ n : ℕ, 6 ≤ n →
  (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) <
    (Nat.nth Nat.Prime (n - 1) : ℝ) ∧
  (Nat.nth Nat.Prime (n - 1) : ℝ) <
    (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) := by
  let _ := Classical.propDecidable
  intro n hn
  by_cases h450 : n ≤ 450
  · exact Dusart1999.dusart_both_6_to_450 n hn h450
  · have h450' : 450 ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge h450)
    refine ⟨?_, Dusart1999.dusart_upper_ge_450 n h450'⟩
    by_cases h260 : n ≤ 2600000
    · exact Dusart1999.dusart_lower_450_to_2600000 n h450' h260
    · exact Dusart1999.dusart_lower_ge_2600000 n (Nat.le_of_lt (Nat.lt_of_not_ge h260))
