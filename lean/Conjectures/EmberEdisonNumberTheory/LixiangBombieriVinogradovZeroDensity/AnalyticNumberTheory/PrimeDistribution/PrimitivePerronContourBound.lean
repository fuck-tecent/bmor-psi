import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.PrimitiveConductorBlockSums
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.TwistedPerron

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.PrimeDistribution.PrimitivePerronContourBound (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Finset Real Complex LixiangAnalyticNumberTheory.DirichletSeries LixiangAnalyticNumberTheory.DirichletLFunctions
open scoped Classical ArithmeticFunction.vonMangoldt
namespace LixiangAnalyticNumberTheory.PrimeDistribution

def PrimitivePerronContourBound : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ}, 2≤q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ {N : ℕ} {c A : ℝ}, 2≤N → 1<c → c≤3/2 → 4≤A →
    let h : ℝ := (N:ℝ)+1/2
    ∃ T ∈ Set.Icc (A+1/4) (A+3/4),
      ‖dirichletContourIntegral (fun n : ℕ => χ n*(Λ n:ℂ)) h c T‖ ≤ C*
        ((1+1/(c-1))*(1+Real.log ((q:ℝ)*(A+3)))+
         Real.sqrt h*(1+Real.log ((q:ℝ)*(A+3)))^2+
         (h^c+1)/T*(1+Real.log ((q:ℝ)*(A+3)))^2+
         characterZeroWeight χ T (fun z=>h^z.re/(1+|z.im|)))

end LixiangAnalyticNumberTheory.PrimeDistribution
