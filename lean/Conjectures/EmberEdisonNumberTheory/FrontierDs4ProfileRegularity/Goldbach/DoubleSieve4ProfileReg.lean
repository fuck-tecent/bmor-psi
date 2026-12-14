import Conjectures.EmberEdisonNumberTheory.FrontierDs4ProfileRegularity.Goldbach.DoubleSieve4ProfileRegFiveC
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ProfileRegularity.Goldbach.DoubleSieve4ProfileRegTwoC

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4ProfileReg (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset

theorem ds4_rho_regular_of : ds4_rho_regular := by
  obtain ⟨C₂, hC₂, h₂⟩ := ds4_rho_regular2_of
  obtain ⟨C₅, hC₅, h₅⟩ := ds4_rho_regular5_of
  refine ⟨C₂ + C₅, add_pos hC₂ hC₅, fun τ hτ => ?_⟩
  obtain ⟨X₂, hX₂, H₂⟩ := h₂ τ hτ
  obtain ⟨X₅, hX₅, H₅⟩ := h₅ τ hτ
  refine ⟨max X₂ X₅, le_trans hX₂ (le_max_left _ _), fun X hX => ?_⟩
  obtain ⟨A₂, V₂⟩ := H₂ X ((le_max_left _ _).trans hX)
  obtain ⟨A₅, V₅⟩ := H₅ X ((le_max_right _ _).trans hX)
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨a0, a1, a2⟩ := A₂ n
    obtain ⟨b0, b1, b2⟩ := A₅ n
    refine ⟨?_, ?_, fun h => ?_⟩
    · unfold ds4Rho; linarith
    · unfold ds4Rho; linarith
    · by_cases h2 : ds4Rho2 τ X n = 0
      · have h5 : ds4Rho5 τ X n ≠ 0 := by
          intro h5; apply h; unfold ds4Rho; rw [h2, h5]; ring
        exact b2 h5
      · exact a2 h2
  · calc ∑ n ∈ Icc 1 (Y X), |ds4Rho τ X (n + 1) - ds4Rho τ X n|
        ≤ ∑ n ∈ Icc 1 (Y X), (|ds4Rho2 τ X (n + 1) - ds4Rho2 τ X n| +
            |ds4Rho5 τ X (n + 1) - ds4Rho5 τ X n|) := by
          refine sum_le_sum fun n _ => ?_
          have e : ds4Rho τ X (n + 1) - ds4Rho τ X n =
              (ds4Rho2 τ X (n + 1) - ds4Rho2 τ X n) + (ds4Rho5 τ X (n + 1) - ds4Rho5 τ X n) := by
            unfold ds4Rho; ring
          rw [e]
          exact abs_add_le _ _
      _ = (∑ n ∈ Icc 1 (Y X), |ds4Rho2 τ X (n + 1) - ds4Rho2 τ X n|) +
            ∑ n ∈ Icc 1 (Y X), |ds4Rho5 τ X (n + 1) - ds4Rho5 τ X n| := sum_add_distrib
      _ ≤ C₂ + C₅ := add_le_add V₂ V₅

end Goldbach
