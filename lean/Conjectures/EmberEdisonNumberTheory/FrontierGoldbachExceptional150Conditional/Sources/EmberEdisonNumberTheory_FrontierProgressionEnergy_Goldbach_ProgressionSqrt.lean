import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierProgressionEnergy_Goldbach_ProgressionSqrtAuxAssembly
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierProgressionEnergy_Goldbach_ProgressionAuxRational

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ProgressionSqrt (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

def ProgressionSumBoundSqrt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
    (((range H).filter (fun j => n₀ + d * j ∈ sumFailures X)).card : ℝ) ≤
      C * Real.sqrt H * (Real.log (2 * X)) ^ B

def ProgressionDiffBoundSqrt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
    (((range H).filter (fun j => n₀ + d * j ∈ diffFailuresAt X)).card : ℝ) ≤
      C * Real.sqrt H * (Real.log (2 * X)) ^ B

def RowSumEnergyBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d →
    A ⊆ (range H).filter (fun j => n₀ + d * j ∈ sumFailures X) →
    (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ)

def RowDiffEnergyBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d →
    A ⊆ (range H).filter (fun j => n₀ + d * j ∈ diffFailuresAt X) →
    (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ)

theorem rowSumEnergyBound_of (hV : MovingWindowBound) : RowSumEnergyBound :=
  ProgressionSqrt.row_energy .sum hV Progression.model_rational_bound

theorem rowDiffEnergyBound_of (hV : MovingWindowBound) : RowDiffEnergyBound :=
  ProgressionSqrt.row_energy .difference hV Progression.model_rational_bound

private theorem card_le_of_energy (A : Finset ℕ) {U : ℝ} (hU : 0 ≤ U)
    (hA : (A.card : ℝ) ^ 4 ≤ U * (Finset.addEnergy A A : ℝ)) : (A.card : ℝ) ≤ U := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simpa using hU
  have hpos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hc : (Finset.addEnergy A A : ℝ) ≤ (A.card : ℝ) ^ 3 := by
    exact_mod_cast ProgressionSqrt.addEnergy_le_card_cube A
  apply le_of_mul_le_mul_right _ (pow_pos hpos 3)
  calc
    _ = (A.card : ℝ) ^ 4 := by ring
    _ ≤ U * (Finset.addEnergy A A : ℝ) := hA
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hU

private theorem progression_count (kind : Progression.PairKind) (hV : MovingWindowBound) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
      ((Progression.hits (Progression.failures kind X) n₀ d H).card : ℝ) ≤
        C * Real.sqrt H * (Real.log (2 * X)) ^ B := by
  obtain ⟨C, B, hC, h⟩ := ProgressionSqrt.row_energy kind hV Progression.model_rational_bound
  refine ⟨C, B, hC, ?_⟩
  intro X n₀ d H hX hd
  have hL : 0 ≤ Real.log (2 * (X : ℝ)) := zero_le_one.trans (Progression.log_scale_ge_one hX)
  exact card_le_of_energy _ (by positivity) (h X n₀ d H _ hX hd Subset.rfl)

theorem progressionSumBoundSqrt_of (hV : MovingWindowBound) : ProgressionSumBoundSqrt :=
  progression_count .sum hV

theorem progressionDiffBoundSqrt_of (hV : MovingWindowBound) : ProgressionDiffBoundSqrt :=
  progression_count .difference hV

end Goldbach
