import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierTypeI2GridCells_Goldbach_DoubleSieve5TypeI2GridCells

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierTypeI2GridCells :
    ((∀ X k : ℕ, k ∈ Goldbach.grid (Goldbach.P X) →
        Set.Ico (Goldbach.α_k X k) (Goldbach.α_k X (k + 1)) ⊆ Set.Ico (0 : ℝ) 1) ∧
      (∀ X : ℕ, Pairwise (fun i j : ℕ =>
        Disjoint (Set.Ico (Goldbach.α_k X i) (Goldbach.α_k X (i + 1)))
          (Set.Ico (Goldbach.α_k X j) (Goldbach.α_k X (j + 1)))))) := by
  exact ⟨fun _ _ hk => Goldbach.DoubleSieve5TypeI2Grid.cell_subset hk,
    Goldbach.DoubleSieve5TypeI2Grid.cell_pairwise⟩
