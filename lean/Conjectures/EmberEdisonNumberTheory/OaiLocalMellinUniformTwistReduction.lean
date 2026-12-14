import Conjectures.EmberEdisonNumberTheory.OaiLocalMellinExponentialZeroFree

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiLocalMellinUniformTwistReduction :
    ((∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
        (23 / 24 : ℝ) < ρ.re → ρ.re < 1 →
        ∃ σ : ℝ, 0 < σ ∧ σ < ρ.re ∧ σ < 1 ∧
          Asymptotics.IsBigO Filter.atTop (fun D : ℝ => OAI.LocalMellinReduction.ShortDraftMellin.mobiusExpSum χ D⁻¹)
            (fun D : ℝ => D ^ σ)) →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
        (23 / 24 : ℝ) < ρ.re → ¬ (χ = 1 ∧ ρ = 1) → χ.LFunction ρ ≠ 0) := by
  intro hbound q _ χ ρ hregion hprincipal
  by_cases hρ : ρ.re < 1
  · obtain ⟨σ, hσpos, hσρ, hσone, htop⟩ := hbound q χ ρ hregion hρ
    by_cases hχ : χ = 1
    · subst χ
      have hρone : ρ ≠ 1 := fun h => hprincipal ⟨rfl, h⟩
      exact OAI.LocalMellinReduction.ShortDraftMellin.principal_dirichlet_exp_zero_free_of_power_bound_only
        q σ hσpos hσone htop ρ hσρ hρone
    · exact OAI.LocalMellinReduction.ShortDraftMellin.dirichlet_exp_zero_free_of_power_bound_only
        χ hχ σ hσpos hσone htop ρ hσρ
  · exact OAI.LocalMellinReduction.ShortDraft.dirichlet_target_of_one_le_re q χ ρ
      (le_of_not_gt hρ) hprincipal
