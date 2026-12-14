import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.AnalyticTools.IntegratedPartialFractions
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.LogWeightedInversion
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.DirichletSeries.Operations
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.Chebyshev
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.CenteredPartialFractions

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.PrimeDistribution.IntegratedExplicitFormula (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section

open Filter MeasureTheory Set
open Complex (I)
open scoped Topology ArithmeticFunction.vonMangoldt
open LixiangAnalyticNumberTheory.AnalyticTools LixiangAnalyticNumberTheory.AnalyticTools.EntireFunctions
open LixiangAnalyticNumberTheory.DirichletSeries LixiangAnalyticNumberTheory.RiemannZeta

namespace LixiangAnalyticNumberTheory.PrimeDistribution

private theorem trivialZetaZero_re_le_one (n : ℕ) : (trivialZetaZero n).re ≤ 1 := by
  simp [trivialZetaZero, Complex.mul_re]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem nontrivial_re_le_one (Z : ZetaZeroEnumeration) (n : ℕ) : (Z.zero n).re ≤ 1 :=
  (mem_criticalStripZeros.mp (Z.mem_strip n)).2.2.le

def integratedZetaZeroSum (Z : ZetaZeroEnumeration) (u : ℝ) : ℂ :=
  integratedPole 1 u - Complex.log (2 * (Real.pi : ℂ)) * (u : ℂ) -
    (∑' n, integratedPole (Z.zero n) u) - ∑' n, integratedPole (trivialZetaZero n) u

private theorem integratedZetaZeroSum_eq_partial (Z : ZetaZeroEnumeration) :
    integratedZetaZeroSum Z = integratedPartialFractions 1 (-Complex.log (2 * (Real.pi : ℂ)))
      Z.zero trivialZetaZero := by
  funext u
  simp only [integratedZetaZeroSum, integratedPartialFractions, neg_mul, sub_eq_add_neg]

theorem continuous_integratedZetaZeroSum (Z : ZetaZeroEnumeration) :
    Continuous (integratedZetaZeroSum Z) := by
  rw [integratedZetaZeroSum_eq_partial]
  exact continuous_integratedPartialFractions _ _ zero_le_one (nontrivial_re_le_one Z)
    trivialZetaZero_re_le_one Z.summable_inv_sq summable_trivialZetaZero_inv_sq

private theorem transform_integratedZetaZeroSum (Z : ZetaZeroEnumeration) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => Complex.exp (-s*u) * integratedZetaZeroSum Z u) (Ioi 0) ∧
    laplaceTransform (integratedZetaZeroSum Z) s =
      (-Complex.log (2 * (Real.pi : ℂ)) + centeredPole 1 s -
        (∑' n, centeredPole (Z.zero n) s) - ∑' n, centeredPole (trivialZetaZero n) s)/s^2 := by
  rw [integratedZetaZeroSum_eq_partial]
  exact laplaceTransform_integratedPartialFractions _ zero_le_one one_ne_zero (by simp)
    Z.zero_ne_zero trivialZetaZero_ne_zero (nontrivial_re_le_one Z) trivialZetaZero_re_le_one
    Z.summable_inv_sq summable_trivialZetaZero_inv_sq hs

theorem exists_laplaceTransform_integratedZetaZeroSum :
    ∃ Z : ZetaZeroEnumeration, ∀ {s : ℂ}, 1 < s.re →
      laplaceTransform (integratedZetaZeroSum Z) s = LSeries (fun n => (Λ n : ℂ)) s / s^2 := by
  obtain ⟨Z, H⟩ := exists_centered_logDeriv_riemannZeta
  refine ⟨Z, fun {s} hs => ?_⟩
  have hs₁ : s ≠ 1 := fun he => by simp [he] at hs
  rw [(transform_integratedZetaZeroSum Z hs).2, LSeries_vonMangoldt_eq hs,
    H hs₁ ((fun {s : ℂ} (h : 1 < s.re) => riemannZeta_ne_zero_of_one_le_re h.le) hs)]

theorem logWeightedSum_vonMangoldt_eq_integral_psi {x : ℝ} (hx : 1 ≤ x) :
    logWeightedSum (fun n => (Λ n : ℂ)) x = ∫ t : ℝ in 1..x, (Chebyshev.psi t : ℂ)/(t : ℂ) := by
  rw [logWeightedSum_eq_integral hx]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [psi_eq_sum_Icc, Complex.ofReal_sum]
  rfl

theorem exists_logWeightedSum_vonMangoldt_eq_integratedZetaZeroSum :
    ∃ Z : ZetaZeroEnumeration, ∀ {x : ℝ}, 1 ≤ x →
      logWeightedSum (fun n => (Λ n : ℂ)) x = integratedZetaZeroSum Z (Real.log x) := by
  obtain ⟨Z, H⟩ := exists_laplaceTransform_integratedZetaZeroSum
  refine ⟨Z, fun {x} hx => ?_⟩
  rcases hx.eq_or_lt with rfl | hx
  · simp [integratedZetaZeroSum, integratedPole, logWeightedSum]
  let a (n : ℕ) : ℂ := Λ n
  have h2 : LSeriesSummable a (2 : ℂ) := LSeriesSummable_vonMangoldt_iff.mpr (by norm_num)
  have hline (t : ℝ) : 1 < ((2 : ℂ)+(t : ℂ)*I).re := by simp
  exact logWeightedSum_eq_of_laplaceTransform (by norm_num : (0 : ℝ) < 2) h2 hx
    (continuous_integratedZetaZeroSum Z).continuousAt
    (transform_integratedZetaZeroSum Z (s := 2) (by norm_num)).1 (fun t => H (hline t))

theorem integratedPole_log (ω : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    integratedPole ω (Real.log x) = ((x : ℂ)^ω-1)/ω^2 := by
  have h := zero_lt_one.trans_le hx
  rw [integratedPole, max_eq_left (Real.log_nonneg hx), Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.ne'),
    ← Complex.ofReal_log h.le, mul_comm ω]

theorem exists_integrated_explicit_formula_psi :
    ∃ Z : ZetaZeroEnumeration, ∀ {x : ℝ}, 1 ≤ x →
      (∫ t : ℝ in 1..x, (Chebyshev.psi t : ℂ)/(t : ℂ)) =
        (x : ℂ)-1 - Complex.log (2*(Real.pi : ℂ))*(Real.log x : ℂ) -
        (∑' n, ((x : ℂ)^(Z.zero n)-1)/(Z.zero n)^2) -
        ∑' n, ((x : ℂ)^(trivialZetaZero n)-1)/(trivialZetaZero n)^2 := by
  obtain ⟨Z, H⟩ := exists_logWeightedSum_vonMangoldt_eq_integratedZetaZeroSum
  refine ⟨Z, fun {x} hx => ?_⟩
  rw [← logWeightedSum_vonMangoldt_eq_integral_psi hx, H hx, integratedZetaZeroSum]
  simp_rw [integratedPole_log _ hx]
  simp

end LixiangAnalyticNumberTheory.PrimeDistribution
