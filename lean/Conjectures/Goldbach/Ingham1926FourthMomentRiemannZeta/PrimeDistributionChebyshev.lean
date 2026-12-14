import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsSummationAbel
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsSummationEulerMaclaurin
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.SumPrimeReciprocals

/- Adapted from AnalyticNumberTheory.PrimeDistribution.Chebyshev, lixiang90 and contributors, Apache 2.0. -/
noncomputable section

open Nat hiding log
open Finset MeasureTheory Set Filter Asymptotics
open scoped Topology Nat.Prime ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.PrimeDistribution

def primePi (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)

@[simp]
theorem primePi_natCast (n : ℕ) : primePi (n : ℝ) = (Nat.primeCounting n : ℝ) := by
  simp [primePi]

private lemma abs_exp_sub_one_le_of_abs_le {u B : ℝ} (hu : |u| ≤ B) :
    |Real.exp u - 1| ≤ Real.exp B * |u| := by
  rcases le_total 0 u with hu0 | hu0
  · have h1 : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu0)
    have h2 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have h3 : Real.exp u - 1 = Real.exp u * (1 - Real.exp (-u)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [abs_of_nonneg h1, abs_of_nonneg hu0, h3]
    calc Real.exp u * (1 - Real.exp (-u))
        ≤ Real.exp u * u := mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le
      _ ≤ Real.exp B * u := by
          gcongr
          exact (le_abs_self u).trans hu
  · have h1 : Real.exp u - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu0)
    have h2 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonpos h1, abs_of_nonpos hu0]
    have h3 : -(Real.exp u - 1) ≤ -u := by linarith
    have hB0 : 0 ≤ B := (abs_nonneg u).trans hu
    have hexpB : 1 ≤ Real.exp B := Real.one_le_exp hB0
    calc -(Real.exp u - 1) ≤ -u := h3
      _ ≤ Real.exp B * (-u) := le_mul_of_one_le_left (by linarith) hexpB

end AnalyticNumberTheory.PrimeDistribution
