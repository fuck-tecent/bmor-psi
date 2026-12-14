import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.FrontierKloostermanInterface
import Conjectures.EmberEdisonNumberTheory.FrontierTypeI2GridTransfer

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Grid (local checkout, sha256 d79c70d8ed6ba0ef816e7a2f2676d3316fbcc5b403beceba412936fa2a0a0b27)
Source Goldbach.DoubleSieve7Defs (local checkout, sha256 0cbbc5846b1e80764b9896cc89b24fc48d6c784f6ea6b53d612cb570059be243).
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs7TypeI2GridOfProvedKloosterman :
    ((DirichletLZerosOnLine →
  ∀ (a σ ρ level K : ℝ) (family : ℕ → Set Goldbach.DS5Plan.TwoSmoothBox),
    0 < a → 0 < σ → 0 < ρ → ρ < min (a / 2) (1 / 30) → 0 < level → 1 ≤ K →
    Goldbach.DS5Plan.HasMaskedTwists family →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Goldbach.sr2Eventually fun X =>
      ∀ (A : Finset ℕ) (b : Goldbach.DS5Plan.TwoSmoothBox) (arc : ℝ → Goldbach.ArcData),
        A ⊆ Finset.Icc X (Goldbach.Y X) →
        Goldbach.x X ^ a ≤ Goldbach.m A →
        b ∈ family X → Goldbach.DS5Plan.FixedBox X b K →
        b.short ≤ Goldbach.x X ^ (1 / 4 - σ) →
        (∀ α ∈ Set.Ico (0 : ℝ) 1, Goldbach.DS5Plan.ArcWide X α (arc α)) →
        MeasurableSet (Goldbach.DS5Plan.spectrum X A level (Goldbach.x X ^ ρ) arc) →
        (∫ α in Goldbach.DS5Plan.spectrum X A level (Goldbach.x X ^ ρ) arc,
          ‖Goldbach.DS5Plan.boxSum X b α‖ ^ 2) ≤ C * Goldbach.x X ^ (1 - δ)) →
DirichletLZerosOnLine →
  ∀ (a σ ρ K : ℝ) (family : ℕ → Set Goldbach.DS5Plan.TwoSmoothBox),
    0 < a → 0 < σ → 0 < ρ → ρ < min (a / 2) (1 / 30) → 1 ≤ K →
    Goldbach.DS5Plan.HasMaskedTwists family →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Goldbach.sr2Eventually fun X =>
      ∀ (A : Finset ℕ) (b : Goldbach.DS5Plan.TwoSmoothBox),
        A ⊆ Finset.Icc X (Goldbach.Y X) →
        Goldbach.x X ^ a ≤ Goldbach.m A →
        b ∈ family X → Goldbach.DS5Plan.FixedBox X b K →
        b.short ≤ Goldbach.x X ^ (1 / 4 - σ) →
        Goldbach.gridMean (Goldbach.P X) (Goldbach.srUpper X A (Goldbach.x X ^ ρ))
          (Goldbach.DS5Plan.boxSum X b) ≤ C * Goldbach.x X ^ (1 - δ)) := by
  intro hcircle hGRH
  exact Goldbach.ds7_grid_transfer (fun _ => hcircle)
    Goldbach.DS7.publishedKloostermanBound_proved hGRH
