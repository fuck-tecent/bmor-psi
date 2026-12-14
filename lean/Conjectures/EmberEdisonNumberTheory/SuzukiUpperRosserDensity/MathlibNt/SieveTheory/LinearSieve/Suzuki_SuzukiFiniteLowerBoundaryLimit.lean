import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLowerSieveAmplitudeLimit

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteLowerBoundaryLimit (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators
open Filter Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def suzukiLowerBoundaryLimit : ℝ :=
  2 * (1 - suzukiEvenSourceLowerLayerLimit 2)

theorem tendsto_suzukiFiniteLowerBoundary
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiFiniteLowerBoundary atTop (𝓝 suzukiLowerBoundaryLimit) := by
  have hmass := tendsto_suzukiEvenSourceLowerPartialSum_real hH
    (s := (2 : ℝ)) (by norm_num)
  unfold suzukiFiniteLowerBoundary suzukiLowerBoundaryLimit
  simpa only [] using ((tendsto_const_nhds.sub hmass).const_mul (2 : ℝ))

theorem suzukiLowerBoundaryLimit_eq_zero_iff :
    suzukiLowerBoundaryLimit = 0 ↔ suzukiEvenSourceLowerLayerLimit 2 = 1 := by
  unfold suzukiLowerBoundaryLimit
  constructor <;> intro h <;> linarith

end MathlibNt.SieveTheory
