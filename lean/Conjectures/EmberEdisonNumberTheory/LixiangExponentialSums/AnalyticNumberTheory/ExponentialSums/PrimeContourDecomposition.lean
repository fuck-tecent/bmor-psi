import Conjectures.EmberEdisonNumberTheory.LixiangExponentialSums.AnalyticNumberTheory.ExponentialSums.SmoothedPrimeSums
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.ExponentialSums.VaughanIdentity
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.CriticalLogPerron
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.IntervalPerronProducts
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.LogPerronLinearity

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.ExponentialSums.PrimeContourDecomposition (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Complex Real Finset MeasureTheory
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open LixiangAnalyticNumberTheory.DirichletSeries LixiangAnalyticNumberTheory.DirichletLFunctions

namespace LixiangAnalyticNumberTheory.ExponentialSums

def primeContourRegularPart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (U V : ℕ) (s : ℂ) : ℂ :=
  intervalCharacterPolynomial χ (fun n => (Λ n : ℂ)) 0 V s +
    intervalCharacterPolynomial χ (fun n => (μ n : ℂ)) 0 U s * (-deriv χ.LFunction s) -
    intervalCharacterPolynomial χ (fun n => (vaughanTypeICoeff U V n : ℂ)) 0 (U*V) s * χ.LFunction s

def primeContourTailPart {q : ℕ} (χ : DirichletCharacter ℂ q) (U V X : ℕ) (s : ℂ) : ℂ :=
  intervalCharacterPolynomial χ (fun n => (vaughanTypeIICoeff U n : ℂ)) U (X/V) s *
    intervalCharacterPolynomial χ (fun n => (Λ n : ℂ)) V X s

set_option maxHeartbeats 600000 in

theorem logSmoothedPsiChar_two_contours {q : ℕ} [NeZero q] (hq : 2≤q)
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) {U V : ℕ} (hV : 1≤V) {x : ℝ} (hx : 0<x) :
    let E := primeContourRegularPart χ U V
    let B := primeContourTailPart χ U V ⌊x⌋₊
    Integrable (logPerronTrace E (1/2) x) ∧ Integrable (logPerronTrace B 1 x) ∧
      logSmoothedPsiChar χ x = logPerronIntegral E (1/2) x + logPerronIntegral B 1 x := by
  intro E B
  have hinv {y : ℝ} (hy : 0<y) := nonprincipal_critical_logPerron_inversion hq hχ hy
  have traces (y : ℝ) := integrable_nonprincipal_critical_logPerron hq hχ y
  have hlog : LSeries.logMul (fun n : ℕ => χ n) = fun n : ℕ => (Real.log n : ℂ)*χ n := by
    funext n
    rw [LSeries.logMul, Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have A := logPerron_intervalCharacterPolynomial χ (fun n => (Λ n : ℂ)) 0 V (by norm_num : (0 : ℝ)<1/2) hx
  have M := logPerron_intervalCharacter_mul χ (fun n => (μ n : ℂ)) (fun n => (Real.log n : ℂ)) 0 U
    (fun s => -deriv χ.LFunction s) hx (fun y _ => (traces y).2) (fun _ hy => hlog ▸ (hinv hy).2.symm)
  have I₁ := logPerron_intervalCharacter_mul χ (fun n => (vaughanTypeICoeff U V n : ℂ)) (fun _ => 1)
    0 (U*V) χ.LFunction hx (fun y _ => (traces y).1) (fun _ hy => by simpa only [one_mul] using (hinv hy).1.symm)
  have II := logPerron_intervalCharacter_product χ (fun n => (vaughanTypeIICoeff U n : ℂ))
    (fun n => (Λ n : ℂ)) U (⌊x⌋₊/V) V ⌊x⌋₊ (by norm_num : (0 : ℝ)<1) hx
  have AM := logPerronIntegral_add A.1 M.1
  have reg := logPerronIntegral_sub AM.1 I₁.1
  refine ⟨reg.1,II.1,?_⟩
  rw [show logPerronIntegral E (1/2) x = _ from reg.2,
    show logPerronIntegral B 1 x = _ from II.2, AM.2, A.2, M.2, I₁.2]
  have H := vaughan_identity_sum x (U := U) hV (fun n => χ n*(Real.log (x/n) : ℂ))
  simpa only [logSmoothedPsiChar, logWeightedSum, ← Icc_add_one_left_eq_Ioc (a := 0), zero_add,
    min_eq_right (Nat.div_le_self _ _), min_comm V ⌊x⌋₊, Nat.cast_mul, one_mul, mul_comm, mul_left_comm, mul_assoc] using H

end LixiangAnalyticNumberTheory.ExponentialSums
