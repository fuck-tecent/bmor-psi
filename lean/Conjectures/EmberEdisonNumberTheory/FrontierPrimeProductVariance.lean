import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtPrefix
import Conjectures.EmberEdisonNumberTheory.FrontierPrimeProductVariance.Goldbach.DoubleSieveBox

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierPrimeProductVariance :
    (by
  classical
  exact DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
        (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
        (∀ i, (Goldbach.sr2Z X Goldbach.dsTheta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ Goldbach.x X) →
        (χ = 1 → ∀ i, 2 ≤ lo i) →
        (∑ s ∈ Finset.Icc (X / 8) (3 * X),
          ‖(∑ n ∈ Finset.Ioc s (s + h), Goldbach.dsBoxCount χ lo hi n) -
            (if χ = 1 then ((Goldbach.dsBoxCont lo hi (s + h) - Goldbach.dsBoxCont lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
          C * Goldbach.L X ^ K * (Goldbach.x X * h + (if χ = 1 then Goldbach.x X * (h : ℝ) ^ 2 / (Goldbach.sr2Z X Goldbach.dsTheta : ℝ) else 0))) := by
  classical
  intro H
  obtain ⟨C, K, hC, hVar⟩ := Goldbach.ds_box_window_fixed_of H
  refine ⟨C, K, hC, ?_⟩
  intro X d h hd χ lo hi hX hdX hh hhX hbox hprincipal
  have hb := @hVar X d h hd χ lo hi hX hdX hh hhX hbox hprincipal
  by_cases hc : χ = 1
  · simpa only [if_pos hc] using hb
  · simpa only [if_neg hc] using hb
