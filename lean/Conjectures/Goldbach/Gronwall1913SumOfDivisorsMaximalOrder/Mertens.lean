import Mathlib
import Conjectures.Goldbach.Gronwall1913SumOfDivisorsMaximalOrder.Chebyshev

-- Adapted under Apache-2.0 from yaxin-lin, lean/Conjectures/Goldbach/Mertens1874ThreePrimeTheorems.lean
-- at ebd5618d9fd8abcd392ac52de7bcd4b8f2a1771d in CGandGameEngineLearner/goldbach-proofs.
-- Names and dependencies are scoped to the local Gronwall argument.
namespace GronwallDivisorTools

/-
L-goldbach-mertens-1874-three-prime-theorems.

The three Mertens estimates with explicit constants are already verified in the module
Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev
(namespace AnalyticNumberTheory.PrimeDistribution, ported from lixiang90's
AnalyticNumberTheory development):
  abs_mertens_one_sub_log_le, abs_mertens_two_sub_le, abs_mertens_three_sub_le,
with constants mertensOneBound, meisselMertensConstant, mertensThreeBound.
The Euler constant limit is Mathlib's Real.tendsto_harmonic_sub_log.
This file only specialises those statements to natural arguments and to the
finite sets used in the task statement.
-/

namespace MertensEstimates

open AnalyticNumberTheory.PrimeDistribution

theorem filter_eq (inst : DecidablePred Nat.Prime) (N : ℕ) :
    @Finset.filter ℕ Nat.Prime inst (Finset.Icc 2 N) = Nat.primesLE N := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.two_le, h⟩, hp⟩

theorem harmonic_tendsto :
    Filter.Tendsto
      (fun K : ℕ => (Finset.sum (Finset.Icc 1 K) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) -
        Real.log (K : ℝ))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  refine Real.tendsto_harmonic_sub_log.congr fun K => ?_
  congr 1
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp only [one_div]

theorem three_pos : 0 < mertensThreeBound := by
  unfold mertensThreeBound
  have h := mertensOneBound_pos
  have h1 : 0 < 2 * mertensOneBound + 1 := by linarith
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) h1

theorem main (inst : DecidablePred Nat.Prime) :
    ∃ M γ C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun K : ℕ => (Finset.sum (Finset.Icc 1 K) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) -
          Real.log (K : ℝ))
        Filter.atTop (nhds γ) ∧
      ∀ N : ℕ, 3 ≤ N →
        |(Finset.sum (@Finset.filter ℕ Nat.Prime inst (Finset.Icc 2 N))
            (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))) - Real.log (N : ℝ)| ≤ C ∧
        |(Finset.sum (@Finset.filter ℕ Nat.Prime inst (Finset.Icc 2 N))
            (fun p : ℕ => (1 : ℝ) / (p : ℝ))) -
          (Real.log (Real.log (N : ℝ)) + M)| ≤ C / Real.log (N : ℝ) ∧
        |(Finset.prod (@Finset.filter ℕ Nat.Prime inst (Finset.Icc 2 N))
            (fun p : ℕ => (1 : ℝ) - 1 / (p : ℝ))) -
          Real.exp (-γ) / Real.log (N : ℝ)| ≤ C / (Real.log (N : ℝ)) ^ 2 := by
  have hB := mertensOneBound_pos
  have hT := three_pos
  refine ⟨meisselMertensConstant, Real.eulerMascheroniConstant,
    2 * mertensOneBound + mertensThreeBound, by linarith, harmonic_tendsto, ?_⟩
  intro N hN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    have : 2 ≤ N := by omega
    exact_mod_cast this
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have h1 := abs_mertens_one_sub_log_le (x := (N : ℝ)) (by linarith)
  have h2 := abs_mertens_two_sub_le hN2
  have h3 := abs_mertens_three_sub_le hN2
  rw [Nat.floor_natCast] at h1 h2 h3
  rw [filter_eq inst N]
  simp only [one_div]
  refine ⟨h1.trans (by linarith), h2.trans ?_, h3.trans ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) hlog.le
  · exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end MertensEstimates

theorem mertensEstimates : (letI := Classical.propDecidable;
∃ M γ C : ℝ, 0 < C ∧
  Filter.Tendsto
    (fun K : ℕ => (Finset.sum (Finset.Icc 1 K) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (K : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ N : ℕ, 3 ≤ N →
    |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))) -
      Real.log (N : ℝ)| ≤ C ∧
    |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun p : ℕ => (1 : ℝ) / (p : ℝ))) -
      (Real.log (Real.log (N : ℝ)) + M)| ≤ C / Real.log (N : ℝ) ∧
    |(Finset.prod ((Finset.Icc 2 N).filter Nat.Prime) (fun p : ℕ => (1 : ℝ) - 1 / (p : ℝ))) -
      Real.exp (-γ) / Real.log (N : ℝ)| ≤ C / (Real.log (N : ℝ)) ^ 2) := by
  exact MertensEstimates.main _

end GronwallDivisorTools
