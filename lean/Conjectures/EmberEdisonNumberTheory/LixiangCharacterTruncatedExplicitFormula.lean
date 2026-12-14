import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.CharacterTruncatedExplicitFormula
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.PrimitiveConductorBlockSums

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangCharacterTruncatedExplicitFormula :
    (∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ x y : ℝ, 4 ≤ x → 0 ≤ y → y ≤ x →
        ‖LixiangAnalyticNumberTheory.PrimeDistribution.psiChar y χ‖ ≤ C *
          (Real.sqrt x * (1 + Real.log ((q : ℝ) * x)) ^ 2 +
            LixiangAnalyticNumberTheory.PrimeDistribution.characterZeroWeight χ (Real.sqrt x) (fun z => x ^ z.re / (1 + |z.im|)))) := by
  obtain ⟨C, hC, h⟩ := LixiangAnalyticNumberTheory.PrimeDistribution.nonprincipal_psi_truncated_explicit_bound
  exact ⟨C, hC, fun q _ χ hχ x y hx hy hyx => h hχ hx hy hyx⟩
