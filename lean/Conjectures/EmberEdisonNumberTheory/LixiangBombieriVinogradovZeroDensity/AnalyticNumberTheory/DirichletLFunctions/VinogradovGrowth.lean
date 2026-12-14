import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.RiemannZeta.HurwitzVinogradov
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.DirichletLFunctions.WeylBound

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.DirichletLFunctions.VinogradovGrowth (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

open Complex Real Finset
open LixiangAnalyticNumberTheory.RiemannZeta LixiangAnalyticNumberTheory.DirichletSeries
namespace LixiangAnalyticNumberTheory.DirichletLFunctions

theorem periodicLFunction_sub_first_period_vinogradov :
    ∃ K : ℝ,0<K ∧ ∃ D : ℝ,0<D ∧ ∀ {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ),
      (∀ j,‖Φ j‖≤1) → ∀ {s : ℂ},0<s.re → 2≤|s.im| →
      ‖ZMod.LFunction Φ s-dirichletPoly (fun n : ℕ => Φ n) q s‖ ≤
        (q:ℝ)^(1-s.re)*(D*(Real.log |s.im|)^(2/3:ℝ)*
          Real.exp (K*(max (1-s.re) 0)^(3/2:ℝ)*Real.log |s.im|)) := by
  obtain ⟨K,hK,D,hD,H⟩ := hurwitzZeta_sub_initial_vinogradov_bound
  exact ⟨K,hK,D,hD,fun Φ hΦ s hσ ht =>
    periodicLFunction_sub_first_period_le Φ hΦ s (fun _ ha => H ha hσ ht)⟩

theorem LFunction_vinogradov_bound :
    ∃ K : ℝ,0<K ∧ ∃ D : ℝ,0<D ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {s : ℂ},0<s.re → 2≤|s.im| → ‖χ.LFunction s‖≤
        (∑ n∈Icc 1 q,(n:ℝ)^(-s.re))+
        (q:ℝ)^(1-s.re)*(D*(Real.log |s.im|)^(2/3:ℝ)*
          Real.exp (K*(max (1-s.re) 0)^(3/2:ℝ)*Real.log |s.im|)) := by
  obtain ⟨K,hK,D,hD,H⟩ := hurwitzZeta_sub_initial_vinogradov_bound
  exact ⟨K,hK,D,hD,fun χ s hσ ht => periodicLFunction_le_of_regular_hurwitz χ
    (norm_char_le_one χ) s (fun _ ha => H ha hσ ht)⟩

end LixiangAnalyticNumberTheory.DirichletLFunctions
