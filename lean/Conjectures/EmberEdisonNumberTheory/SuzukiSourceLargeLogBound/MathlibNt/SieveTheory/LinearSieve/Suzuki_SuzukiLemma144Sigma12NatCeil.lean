import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiClaim146FullInternal
import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiClaim1413Internal
import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma144CaseISuccessor

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Sigma12NatCeil (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
open SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure

set_option maxHeartbeats 1600000 in
noncomputable def sigma12ContractionMultiplier (σ Δ : ℝ) : ℝ :=
  (1 - 1 / σ) ^ (1 - Δ)

set_option maxHeartbeats 1600000 in
noncomputable def sigma12InheritedBudget
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D z : ℕ) (C K d Δ s : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
    (Real.log (D : ℝ)) ^ (-Δ) * errorEnvelope H N (D : ℝ) d s

set_option maxHeartbeats 1600000 in
noncomputable def sigma12EndpointRemainder
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D z : ℕ) (C K d Δ s σ : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
    (Real.log (D : ℝ)) ^ (-Δ) *
      ((6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ s /
          Real.log ((D : ℝ) ^ (1 / σ))) * (s / s))

set_option maxHeartbeats 1600000 in
theorem exists_sigma12_sameC_strictFactor
    {σ Δ : ℝ} (hσ : 1 < σ) (hΔ : Δ < 1) :
    ∃ q : Lemma144StrictFactor,
      q.ρ = (1 + sigma12ContractionMultiplier σ Δ) / 2 ∧
      sigma12ContractionMultiplier σ Δ < q.ρ := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hbasepos : 0 < 1 - 1 / σ := sub_pos.mpr ((div_lt_one hσ0).2 hσ)
  have hbaselt : 1 - 1 / σ < 1 := by
    have : 0 < 1 / σ := one_div_pos.mpr hσ0
    linarith
  have hexp : 0 < 1 - Δ := sub_pos.mpr hΔ
  have ha0 : 0 ≤ sigma12ContractionMultiplier σ Δ := by
    exact Real.rpow_nonneg hbasepos.le _
  have ha1 : sigma12ContractionMultiplier σ Δ < 1 := by
    exact Real.rpow_lt_one hbasepos.le hbaselt hexp
  let q : Lemma144StrictFactor :=
    { ρ := (1 + sigma12ContractionMultiplier σ Δ) / 2
      nonneg := by linarith
      lt_one := by linarith }
  refine ⟨q, rfl, ?_⟩
  dsimp [q]
  linarith

end MathlibNt.SieveTheory
