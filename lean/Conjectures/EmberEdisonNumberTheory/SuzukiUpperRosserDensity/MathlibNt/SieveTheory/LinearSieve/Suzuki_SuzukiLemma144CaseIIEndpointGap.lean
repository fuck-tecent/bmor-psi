import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma144CaseIIOddSuccessorSameC
import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIEndpointGap (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
noncomputable def caseIIOddClaim145Endpoint
    (S : BoundingSieve) (d : ℝ) (N D : ℕ) : ℝ :=
  suzukiActualT S N D
    ⌈(D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)⌉₊

end MathlibNt.SieveTheory
