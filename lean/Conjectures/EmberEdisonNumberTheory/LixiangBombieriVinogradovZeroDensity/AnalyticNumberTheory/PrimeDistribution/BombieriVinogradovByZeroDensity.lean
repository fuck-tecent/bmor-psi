import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.CharacterTruncatedExplicitFormula
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.DensityMaximalProgressions
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.MaximalChebyshevTransfer

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovByZeroDensity (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Finset
open scoped Classical
namespace LixiangAnalyticNumberTheory.PrimeDistribution

theorem primitive_dyadic_mean_by_zero_density :
    ∃ C : ℝ,0<C ∧ ∀{Q R : ℕ}{x : ℝ},1≤Q → R≤2*Q → 4≤x → (Q:ℝ)≤Real.sqrt x →
      (∑q∈Ioc Q R,(q.totient:ℝ)⁻¹*∑χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        maximalPsiCharNorm x χ) ≤
      C*(Real.sqrt x*Q*(Real.log x)^11+x*(Q:ℝ)^(-(1/3:ℝ))*(Real.log x)^10) :=
  primitive_dyadic_mean_of_explicit_bound primitivePsiExplicitBound

theorem primitive_maximal_mean_by_zero_density (A : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀{x Q : ℝ},2≤x → 1≤Real.log x → 1≤Q →
      Q≤x^(1/2:ℝ)/(Real.log x)^(⌈A⌉₊+11) →
      (∑q∈Icc 2 ⌊Q⌋₊,(q.totient:ℝ)⁻¹*∑χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        maximalPsiCharNorm x χ)≤C*x/(Real.log x)^A :=
  primitive_density_maximal_log_saving primitivePsiExplicitBound A

theorem bombieriVinogradov_by_zero_density : BombieriVinogradovStatement :=
  bombieriVinogradov_of_density_explicit primitivePsiExplicitBound

theorem bombieriVinogradov_maximal_by_zero_density (k : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀{x Q : ℝ},4≤x → 1≤Q →
      Q≤Real.sqrt x/(Real.log x)^(k+12) →
      (∑q∈Icc 1 ⌊Q⌋₊,maximalPsiAPError x q)≤C*x/(Real.log x)^k :=
  bombieriVinogradov_maximal_of_density_explicit primitivePsiExplicitBound k

theorem bombieriVinogradov_maximal_theta_by_zero_density (k : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀{x Q : ℝ},4≤x → 1≤Q → Q≤Real.sqrt x/(Real.log x)^(k+12) →
      (∑q∈Icc 1 ⌊Q⌋₊,maximalThetaAPError x q)≤C*x/(Real.log x)^k :=
  maximal_mean_transfer_at_level (by omega) (by positivity)
    (fun {x} hx {q} hq => maximalThetaAPError_le_maximalPsi_add_sqrt hx hq)
    (bombieriVinogradov_maximal_by_zero_density k)

theorem bombieriVinogradov_maximal_pi_by_zero_density (k : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀{x Q : ℝ},4≤x → 1≤Q → Q≤Real.sqrt x/(Real.log x)^(k+12) →
      (∑q∈Icc 1 ⌊Q⌋₊,maximalPiAPError x q)≤C*x/(Real.log x)^k :=
  maximal_mean_transfer_at_level (by omega) (by positivity)
    (fun {x} hx {q} hq => maximalPiAPError_le_maximalPsi_add_sqrt hx hq)
    (bombieriVinogradov_maximal_by_zero_density k)

end LixiangAnalyticNumberTheory.PrimeDistribution
