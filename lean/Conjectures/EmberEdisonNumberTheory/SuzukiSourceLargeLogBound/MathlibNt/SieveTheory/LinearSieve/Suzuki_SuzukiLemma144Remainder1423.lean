import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma144CaseIAbsorption

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Remainder1423 (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def caseI1423RemainderUnit (B D σ : ℝ) : ℝ :=
  B / (Real.log (Real.log D) * σ)

noncomputable def caseI1423Sigma11Endpoint
    (S : BoundingSieve) (N D z : ℕ) (K s σ : ℝ) : ℝ :=
  suzukiVProduct S (z : ℝ) *
    (6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) (s - 1) /
      Real.log ((D : ℝ) ^ (1 / σ)))

noncomputable def caseI1423Sigma12Endpoint
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D z : ℕ) (C K d Δ s σ : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
    (Real.log (D : ℝ)) ^ (-Δ) *
      (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
        (D : ℝ) d Δ s / Real.log ((D : ℝ) ^ (1 / σ)))

end MathlibNt.SieveTheory
