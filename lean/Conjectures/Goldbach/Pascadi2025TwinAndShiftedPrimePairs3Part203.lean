import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsGlobal
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsBridge
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCombine

/-!
For each fixed positive shift 2k, a signed sieve with a finite table of
local allocation costs gives the upper bound. Four- and five-prime products
are estimated separately. The terminal estimate uses the verified
Dirichlet character theorem in Main.
-/

theorem Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203 : (
letI := Classical.propDecidable;
(∀ (ε : ℝ), 0 < ε →
  ∃ X₀ : ℝ, 4 ≤ X₀ ∧
    ∀ (x : ℝ), X₀ ≤ x →
      ∀ P : ℕ, 3 ≤ P →
        (((Finset.Icc 2 ⌊x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
          (((3203 : ℝ) / 1000) + ε) * 2 *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => p.Prime),
              (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            x / ((Real.log x) ^ 2)) ∧
(∀ (k : ℕ) (ε : ℝ), 1 ≤ k → 0 < ε →
  ∃ X₁ : ℝ, 4 ≤ X₁ ∧
    ∀ (x : ℝ), X₁ ≤ x →
      ∀ P : ℕ, 3 ≤ P →
        (((Finset.Icc 2 ⌊x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p + 2 * k).Prime)).card : ℝ) ≤
          (((3203 : ℝ) / 1000) + ε) * 2 *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => p.Prime),
              (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 (2 * k)).filter (fun p : ℕ => p.Prime ∧ (p ∣ k)),
              (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
            x / ((Real.log x) ^ 2))) := by
  have h : PS.ShiftDistribution := PS.distribution PS.all_columns WangSieve.sing_half
  exact PS.finish (PS.all_pairs h)
