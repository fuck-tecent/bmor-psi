import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132FiniteHatUniformInterface (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

def Section13FiniteLayerHatUniform (H : Section13HatLayers) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) (x : ℝ),
    1 ≤ M →
    x ∈ KappaOneModel.parityDomain 2 M →
    x * finiteSourceLayer 1 2 M x ≤
      C * x ^ 2 * H.T (ErrorSign.ofDepth M) x

theorem finiteSourceLayer_le_uniform_mul_hat
    {H : Section13HatLayers}
    (hbridge : Section13FiniteLayerHatUniform H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) (x : ℝ),
      1 ≤ M →
      0 < x →
      x ∈ KappaOneModel.parityDomain 2 M →
      finiteSourceLayer 1 2 M x ≤
        C * (x * H.T (ErrorSign.ofDepth M) x) := by
  obtain ⟨C, hC, hmajor⟩ := hbridge
  refine ⟨C, hC, ?_⟩
  intro M x hM hx hxdom
  apply le_of_mul_le_mul_left _ hx
  calc
    x * finiteSourceLayer 1 2 M x ≤
        C * x ^ 2 * H.T (ErrorSign.ofDepth M) x := hmajor M x hM hxdom
    _ = x * (C * (x * H.T (ErrorSign.ofDepth M) x)) := by ring

theorem finiteSourceLayer_pred_le_uniform_oppositeHat
    {H : Section13HatLayers}
    (hbridge : Section13FiniteLayerHatUniform H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (s : ℝ),
      2 ≤ N →
      2 ≤ s →
      s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) →
      finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
        C * ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) := by
  obtain ⟨C, hC, hmajor⟩ := finiteSourceLayer_le_uniform_mul_hat hbridge
  refine ⟨C, hC, ?_⟩
  intro N s hN hs hsdom
  have hpred : 1 ≤ N - 1 := by omega
  have hx : 0 < s - 1 := by linarith
  have h := hmajor (N - 1) (s - 1) hpred hx hsdom
  rw [ErrorSign.ofDepth_pred_eq_opposite (by omega : 1 ≤ N)] at h
  exact h

end MathlibNt.SieveTheory
