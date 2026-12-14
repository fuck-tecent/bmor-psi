import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma144CaseIEvenEndpoint
import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma144RecursiveCoordinateSourceSigma

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIEvenEndpointFinal (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
def Lemma144EvenEndpointMovingIH
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (n Dmin : ℕ) : Prop :=
  ∀ D z : ℕ, Dmin ≤ D → 2 ≤ D → 2 ≤ z →
    ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 n →
      x ≤ sourceSigma (D : ℝ) d →
      (D : ℝ) ^ (1 / x) = (z : ℝ) →
      suzukiActualT S n D z ≤
        suzukiVProduct S z *
          (finiteSourceLayer 1 2 n x +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H n (D : ℝ) d x *
                (Real.log (D : ℝ)) ^ (-Δ))

set_option maxHeartbeats 2000000 in
def CaseIEvenEndpointSigma11Edge (S : BoundingSieve) (M D : ℕ) (K σ : ℝ) : Prop :=
  sigmaEleven (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) S.nu
      (fun p => suzukiVProduct S p)
      (suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) 2 M D σ 2 ≤
    suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
      finiteSourceLayer 1 2 M 2 +
    suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
      (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
        Real.log ((D : ℝ) ^ (1 / σ)))

end MathlibNt.SieveTheory
