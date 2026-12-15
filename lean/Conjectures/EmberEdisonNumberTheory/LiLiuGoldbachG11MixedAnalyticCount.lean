import Mathlib
import Conjectures.EmberEdisonNumberTheory.GoldbachG11GoodSwitchedTotal.MathlibNt.SieveTheory.LiLiuGoldbachG11MixedAnalyticCount

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LiLiuGoldbachG11MixedAnalyticMain and MathlibNt.SieveTheory.LiLiuGoldbachG11MixedAnalyticCount (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachG11MixedAnalyticCount :
    (∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 1 < K ∧ ∀ δ θ : ℝ,
    0 ≤ δ → δ < 1/4 → 0 < θ → θ < 1/8 →
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → ∀ ε ρ : ℝ,
    1 < ρ → ρ ≤ 5/4 →
      MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachG11MixedDensityMain N ε ρ δ θ (Real.sqrt N) ≤
        MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachG11GridAnalyticMain N ε ρ δ θ C K) ∧
(∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 1 < K ∧ ∀ A : ℕ, ∀ ε ρ δ θ : ℝ,
    0 < ε → ε ≤ 1 → 1 < ρ → ρ ≤ 5/4 →
    0 < δ → δ < 1/4 → 0 < θ → θ < 1/8 →
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachG11GoodSwitchedTotal N ε ((N : ℝ)^(4/53 : ℝ))
        ((N : ℝ)^(4/33 : ℝ)) : ℝ) ≤
        MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachG11GridAnalyticMain N ε ρ δ θ C K+5*(N : ℝ)/Real.log (N : ℝ)^A) := by
  exact ⟨MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachG11MixedDensity_analytic_upper,
    MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachG11GoodSwitchedTotal_le_analyticMain⟩
