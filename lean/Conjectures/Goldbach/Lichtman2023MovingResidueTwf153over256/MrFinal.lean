import Main
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPeelSum
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrShell
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrLongCore
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMedium
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPrime
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelect
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrRows
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCenter
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixed
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrBad
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrStrip
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrWindows
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSplit
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrFullMoment
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPulseEnergy
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPrice
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrEntry
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecFinal

/-! Combining the scaled spectral estimate with the full shifted window and the
three prime-factor cases. The sign and unit restrictions travel separately. -/

namespace MR

theorem moving : (letI := Classical.propDecidable;
∀ (ε A : ℝ), 0 < ε → ε < (1 : ℝ) / 10 → 0 < A →
  ∃ C_mr : ℝ, 0 < C_mr ∧
    ∀ (x Q : ℝ) (a : ℤ) (lam : ℕ → ℝ),
      3 ≤ x → 1 ≤ Q → Q ≤ (x ^ (((153 : ℝ) / 256) - ε)) →
      a ≠ 0 → (Int.natAbs a : ℝ) ≤ (x ^ (1 + ε / 4)) →
      (∀ q : ℕ, (q = 0 ∨ Q < (q : ℝ)) → lam q = 0) →
      (∀ (R S T : ℝ), 1 ≤ R → 1 ≤ S → 1 ≤ T → R * S * T = Q →
        ∃ (α β γ : ℕ → ℝ),
          (∀ n : ℕ, |α n| ≤ 1 ∧ ((n = 0 ∨ R < (n : ℝ)) → α n = 0)) ∧
          (∀ n : ℕ, |β n| ≤ 1 ∧ ((n = 0 ∨ S < (n : ℝ)) → β n = 0)) ∧
          (∀ n : ℕ, |γ n| ≤ 1 ∧ ((n = 0 ∨ T < (n : ℝ)) → γ n = 0)) ∧
          (∀ q : ℕ, 1 ≤ q →
            lam q = ∑ r ∈ q.divisors, ∑ s ∈ (q / r).divisors,
              α r * β s * γ (q / (r * s)))) →
      |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        lam q *
          ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
              ArithmeticFunction.vonMangoldt n) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
               ArithmeticFunction.vonMangoldt n))| ≤
        C_mr * x / ((Real.log x) ^ A)) := by
  intro ε A hε he hA
  have hfull := Rates.moment_all_of_scaled (Rates.scaledMoment ε hε he)
  have hfar := far_of_entry hfull (Rates.energy_at ε) Rates.block_bound
  have hgood := good_of_windows (cover ε) (stripBound ε) hfar
  have hsmooth := smooth_of_parts hgood (badSharpBound ε) (badZeroBound ε)
    (mixedBound ε) (ppBound ε)
  have hmedium := medium_of_peel (peel_of_cell (cell_of_smooth hsmooth))
  have hmid := medium_leaf_saving LFunction_eq_zero_re hmedium
  exact target hε he (shell_of_cases (single_saving ε)
    (wide_saving_of_sparse ε sparse) hmid) A hA

end MR
