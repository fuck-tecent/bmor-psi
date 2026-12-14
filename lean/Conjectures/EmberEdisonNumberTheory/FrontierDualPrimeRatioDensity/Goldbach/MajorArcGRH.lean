import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.MajorArcGRHAux

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.MajorArcGRH (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

theorem charSumBound_of_GRH (H : DirichletLZerosOnLine) : ∃ K : ℝ, 0 < K ∧ CharSumBound K := by
  obtain ⟨K, hK, hχ⟩ := majorArc_character_bound H
  refine ⟨K, hK, ?_⟩
  intro q _ χ M hM
  by_cases hc : χ = 1
  · simpa [expSum, e, hc] using hχ q χ M 0 hM (by norm_num)
  · simpa [expSum, e, hc] using hχ q χ M 0 hM (by norm_num)

theorem majorArcBound (H : DirichletLZerosOnLine) : MajorArcBound := by
  obtain ⟨K, hK, hχ⟩ := charSumBound_of_GRH H
  exact majorArcBound_of_charSumBound hK hχ

end Goldbach
