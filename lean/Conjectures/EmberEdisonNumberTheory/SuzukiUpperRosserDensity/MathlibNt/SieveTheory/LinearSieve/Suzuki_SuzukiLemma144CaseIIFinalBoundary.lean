import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma144FiniteInductionBoundary

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIFinalBoundary (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

def Lemma144CaseIISameCAt
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D : ℕ) (d Δ C K s : ℝ) : Prop :=
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 2 = N % 2),
      suzukiSourceV S n D z) ≤
    suzukiVProduct S (z : ℝ) *
      (finiteSourceLayer 1 2 N s +
        C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
          (Real.log (D : ℝ)) ^ (-Δ))

end MathlibNt.SieveTheory
