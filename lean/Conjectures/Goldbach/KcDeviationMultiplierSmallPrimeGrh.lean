import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.Goldbach.KcDeviationProgressionThreshold
import Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeGrh.Assembly

-- Proposition 3AH(i) under GRH: positive proportion of even integers n in [X, X + H]
-- with both rho_a^-(n; h) and rho_a^+(n; h) of order h / (a * log X * log h) at the
-- threshold h >= c0 * a * log X * log log X.
-- Attribution: Chris Karalis and Robert Cleveland, Zenodo record 24943007 (CC BY 4.0),
-- Proposition 3AH(i), Appendix S Part 2 and Appendix O.

theorem Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeGrh : (by
  classical
  exact
    ∀ (D c0 K : ℝ), 1 < D → 0 < c0 → 0 < K → ∀ (s : ℕ), 1 ≤ s → ∃ (c X0 : ℝ), 0 < c ∧ ∀ (h : ℝ), 3 ≤ h → ∀ (a : ℕ), 0 < a → Odd a → a.primeFactors.card ≤ s → ∀ (X H : ℝ), X0 ≤ X → (a : ℝ) ≤ (Real.log X) ^ K → (a : ℝ) ^ (19/40 : ℝ) * (2 * X) ^ (21/40 : ℝ) ≤ H → H ≤ X → c0 * (a : ℝ) * Real.log X * Real.log (Real.log X) ≤ h → h ≤ (Real.log X) ^ D → (((Finset.Icc (Nat.ceil X) (Nat.floor (X + H))).filter (fun n : ℕ => Even n ∧ (((Finset.Icc 3 (Nat.floor h)).filter (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) - (p : ℤ) = (a : ℤ) * (q : ℤ))).card : ℝ) ≥ c * h / ((a : ℝ) * Real.log X * Real.log h) ∧ (((Finset.Icc 3 (Nat.floor h)).filter (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + (p : ℤ) = (a : ℤ) * (q : ℤ))).card : ℝ) ≥ c * h / ((a : ℝ) * Real.log X * Real.log h))).card : ℝ) ≥ c * H) := by
  exact KcMultSmallPrime.main_theorem
    (Conjectures.Goldbach.RhSchoenfeldPiAssembly LFunction_ne_zero_of_half_lt_re)
    Conjectures.Goldbach.KcDeviationProgressionThreshold
