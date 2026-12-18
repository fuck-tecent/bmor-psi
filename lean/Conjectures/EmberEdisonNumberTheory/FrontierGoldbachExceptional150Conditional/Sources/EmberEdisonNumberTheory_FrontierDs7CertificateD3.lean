import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD3_Goldbach_DoubleSieve7Data150DegreeChargeD3

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD3 :
    ((∀ b : Goldbach.DS7.Finite.Component, b ∈ Goldbach.DS7.Finite.MeshSide.shared.components →
      (Goldbach.DS7.Finite.priceInterval 20000000 (Goldbach.DS7.Finite.w150D3Charge b)).Contains
        (∫ x : Fin 2 → ℝ in Goldbach.DS6.sortedSlice Goldbach.DS7.Finite.small150.exponent 2,
          Goldbach.DS7.Finite.Five.function Goldbach.DS7.Finite.witness150Tables Goldbach.DS7.Finite.witness150Grid Goldbach.DS7.Finite.witness150Grid b
            (.composite 3 (Goldbach.DS5Plan.closeSlice x)) / ∏ i, Goldbach.DS5Plan.closeSlice x i)) ∧
      (∀ u : Fin 3 → ℝ, Goldbach.DS7.Finite.witness150Grid.openType (.composite 3 u) →
        Goldbach.DS7.Finite.Five.function Goldbach.DS7.Finite.witness150Tables Goldbach.DS7.Finite.witness150Grid Goldbach.DS7.Finite.witness150Grid
          (.residual .fifth) (.composite 3 u) ≤ (180 : ℝ) / 20000000)) := by
  exact ⟨fun b hb => Goldbach.DS7.Finite.w150D3Charge_bounds hb,
    fun u hu => Goldbach.DS7.Finite.w150D3Charge_terminal hu⟩
