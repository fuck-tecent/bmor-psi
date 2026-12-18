import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierKloostermanInterface
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierTypeI2GridTransfer_Goldbach_DoubleSieve5LocalFourierAuxMasks
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierTypeI2GridTransfer_Goldbach_DoubleSieve5TypeI2GridTransfer

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Conjectures.EmberEdisonNumberTheory.FrontierTypeI2GridTransfer (v0.2.0).
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierTypeI2GridTransfer :
    (let spectralTypeI2Circle : Prop :=
      Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2) → DirichletLZerosOnLine →
        ∀ (a σ ρ level K : ℝ)
          (family : ℕ → Set Goldbach.DS5Plan.TwoSmoothBox),
          0 < a → 0 < σ → 0 < ρ → ρ < min (a / 2) (1 / 30) → 0 < level → 1 ≤ K →
          Goldbach.DS5Plan.HasMaskedTwists family →
          ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Goldbach.sr2Eventually fun X =>
            ∀ (A : Finset ℕ) (b : Goldbach.DS5Plan.TwoSmoothBox)
              (arc : ℝ → Goldbach.ArcData),
              A ⊆ Finset.Icc X (Goldbach.Y X) →
              Goldbach.x X ^ a ≤ Goldbach.m A →
              b ∈ family X → Goldbach.DS5Plan.FixedBox X b K →
              b.short ≤ Goldbach.x X ^ (1 / 4 - σ) →
              (∀ α ∈ Set.Ico (0 : ℝ) 1,
                Goldbach.DS5Plan.ArcWide X α (arc α)) →
              MeasurableSet (Goldbach.DS5Plan.spectrum X A level
                (Goldbach.x X ^ ρ) arc) →
              (∫ α in Goldbach.DS5Plan.spectrum X A level
                  (Goldbach.x X ^ ρ) arc,
                ‖Goldbach.DS5Plan.boxSum X b α‖ ^ 2) ≤
                C * Goldbach.x X ^ (1 - δ);
     let spectralTypeI2Grid : Prop :=
      Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2) → DirichletLZerosOnLine →
        ∀ (a σ ρ K : ℝ) (family : ℕ → Set Goldbach.DS5Plan.TwoSmoothBox),
          0 < a → 0 < σ → 0 < ρ → ρ < min (a / 2) (1 / 30) → 1 ≤ K →
          Goldbach.DS5Plan.HasMaskedTwists family →
          ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Goldbach.sr2Eventually fun X =>
            ∀ (A : Finset ℕ) (b : Goldbach.DS5Plan.TwoSmoothBox),
              A ⊆ Finset.Icc X (Goldbach.Y X) →
              Goldbach.x X ^ a ≤ Goldbach.m A →
              b ∈ family X → Goldbach.DS5Plan.FixedBox X b K →
              b.short ≤ Goldbach.x X ^ (1 / 4 - σ) →
              Goldbach.gridMean (Goldbach.P X)
                (Goldbach.srUpper X A (Goldbach.x X ^ ρ))
                (Goldbach.DS5Plan.boxSum X b) ≤
                C * Goldbach.x X ^ (1 - δ);
     Goldbach.DS5Plan.gridTransfer ∧
       (spectralTypeI2Circle → spectralTypeI2Grid)) := by
  dsimp only
  exact ⟨Goldbach.ds5_grid_transfer, Goldbach.ds7_grid_transfer⟩
