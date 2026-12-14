import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiCaseIIEndpointCoefficientUniform

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIExactRatioCoefficients (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def caseIIAlgebraicEndpointCoeffSourceLarge
    (N : ℕ) (D σ K : ℝ) : ℝ :=
  9 * K * finiteSourceLayer 1 2 N 3 +
    18 * K ^ 2 * σ * (1 + 3 * K / Real.log D) *
      finiteSourceLayer 1 2 (N - 1) 2

noncomputable def caseIIQDRelativeEndpointCoeffSourceLarge
    (D Δ K : ℝ) : ℝ :=
  216 * K ^ 2 * (1 + 3 * K / Real.log D) * ((3 : ℝ) / 2) ^ Δ

noncomputable def caseIIEndpointRelativeCoeffSourceLarge
    (N : ℕ) (D Δ σ K : ℝ) : ℝ :=
  caseIIAlgebraicEndpointCoeffSourceLarge N D σ K * (Real.log D) ^ (Δ - 1) +
    σ * caseIIQDRelativeEndpointCoeffSourceLarge D Δ K / Real.log D +
    27 * K * (Real.log D) ^ (Δ - 1)

end MathlibNt.SieveTheory
