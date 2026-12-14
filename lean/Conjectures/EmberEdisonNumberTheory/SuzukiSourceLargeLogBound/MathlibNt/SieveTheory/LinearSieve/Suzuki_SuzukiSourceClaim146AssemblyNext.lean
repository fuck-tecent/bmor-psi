import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiSection13BridgeAssembly
import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiMovingDDEAsymptoticClosure
import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma1028FirstCrossing

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSourceClaim146AssemblyNext (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace SourceClaim146AssemblyNext

open BridgeAssembly

set_option maxHeartbeats 800000 in
def SourceCutoffLogDomination
    (K A d M : ℝ) : Prop :=
  0 < d ∧
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧ ∀ t : ℝ, M ≤ t → t ≤ sourceSigma D d →
      2 * (d + 1) * K ^ 2 * A *
          max 1 (Real.log (1 + t ^ d / Real.log D)) ≤
        Real.log (Real.exp 1 * t)

set_option maxHeartbeats 800000 in
def Proposition131MovingDelayedCurrentRatioOnSource
    (H : Section13HatLayers) (sign : ErrorSign) (d M : ℝ) : Prop :=
  0 < d ∧ 1 < M ∧
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧
    ∀ t : ℝ, M ≤ t → t ≤ sourceSigma D d →
      2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
          weightedHat H sign t ≤ t * H.T sign.opposite (t - 1)

end SourceClaim146AssemblyNext
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
