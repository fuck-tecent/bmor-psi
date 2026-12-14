import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.DirichletLFunctions.ExplicitFormulaWeights
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.PrimitivePerronContourBound

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.PrimeDistribution.SignedPerronWeights (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Complex Finset Set MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open LixiangAnalyticNumberTheory.DirichletSeries

namespace LixiangAnalyticNumberTheory.DirichletLFunctions

theorem norm_perronDifferenceWeight_sub_le {x y : ℝ} (hx : 1≤x) (hy : 1≤y) {z : ℂ}
    (hl : 0<z.re) (hu : z.re≤1) :
    ‖perronDifferenceWeight x z-perronDifferenceWeight y z‖≤|x-y| := by
  have hzn : z≠0 := by intro h; simp [h] at hl
  have he := integral_cpow (a:=y) (b:=x) (r:=z-1) (Or.inl (by simp; linarith))
  rw [sub_add_cancel] at he
  have hid : perronDifferenceWeight x z-perronDifferenceWeight y z=
      ∫ v : ℝ in y..x,(v:ℂ)^(z-1) := by
    rw [perronDifferenceWeight_eq (by linarith) hzn,perronDifferenceWeight_eq (by linarith) hzn,he]
    ring
  rw [hid]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=y) (b:=x) (C:=1)
    (f:=fun v : ℝ => (v:ℂ)^(z-1)) (by
      intro v hv
      have hv' := (le_min hx hy).trans (show min x y≤v by
        rw [min_comm]; exact (Set.uIoc_subset_uIcc hv).1)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),Complex.sub_re,Complex.one_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hv' (by linarith))
  simpa using H

end LixiangAnalyticNumberTheory.DirichletLFunctions

namespace LixiangAnalyticNumberTheory.PrimeDistribution

open LixiangAnalyticNumberTheory.DirichletLFunctions

def characterPerronZeroSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  ∑ z∈characterStripZeros χ T,(characterZeroMultiplicity χ z:ℂ)*perronDifferenceWeight x z

def PrimitiveSignedPerronContourBound : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ}, 2≤q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ {N : ℕ} {c A : ℝ}, 2≤N → 1<c → c≤3/2 → 4≤A →
    let h : ℝ := (N:ℝ)+1/2
    ∃ T ∈ Set.Icc (A+1/4) (A+3/4),
      ‖dirichletContourIntegral (fun n : ℕ => χ n*(Λ n:ℂ)) h c T+characterPerronZeroSum χ h T‖≤C*
        ((1+1/(c-1))*(1+Real.log ((q:ℝ)*(A+3)))+
         Real.sqrt h*(1+Real.log ((q:ℝ)*(A+3)))^2+
         (h^c+1)/T*(1+Real.log ((q:ℝ)*(A+3)))^2)

end LixiangAnalyticNumberTheory.PrimeDistribution
