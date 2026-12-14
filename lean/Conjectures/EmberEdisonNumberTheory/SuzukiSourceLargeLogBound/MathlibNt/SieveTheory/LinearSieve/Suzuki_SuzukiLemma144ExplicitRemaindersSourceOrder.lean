import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma144CaseIAbsorption

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144ExplicitRemaindersSourceOrder (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in
noncomputable def caseISigmaZeroDirectRemainder
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D : ℕ) (C145 K d Δ : ℝ) : ℝ :=
  C145 * claim14_5Scale S H N (D : ℝ) d Δ
    (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)

set_option maxHeartbeats 1600000 in
theorem suzukiVProduct_mono_antitone
    (S : BoundingSieve) {x y : ℝ} (hxy : x ≤ y) :
    suzukiVProduct S y ≤ suzukiVProduct S x := by
  classical
  unfold suzukiVProduct
  simp only [Finset.prod_filter]
  apply Finset.prod_le_prod₀
  · intro p hp
    split_ifs
    · have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
      exact sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le
    · norm_num
  · intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
    by_cases hpy : (p : ℝ) < y
    · by_cases hpx : (p : ℝ) < x
      · simp [hpy, hpx]
      · simp [hpy, hpx]
        exact (S.nu_pos_of_prime p hpprime hpdiv).le
    · have hnpx : ¬ (p : ℝ) < x := fun hpx => hpy (hpx.trans_le hxy)
      simp [hpy, hnpx]

set_option maxHeartbeats 1600000 in
theorem log_rpow_one_div_sourceSigma
    {D d : ℝ} (hD : 0 < D) :
    Real.log (D ^ (1 / sourceSigma D d)) =
      Real.log D / sourceSigma D d := by
  rw [Real.log_rpow hD]
  ring

set_option maxHeartbeats 1600000 in
theorem caseISigmaZeroDirectRemainder_le_sourceOrder
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D z : ℕ} {C C145 K d Δ : ℝ}
    (hD : 1 < (D : ℝ))
    (hll : 0 < Real.log (Real.log (D : ℝ)))
    (hlllog : Real.log (Real.log (D : ℝ)) ≤ Real.log (D : ℝ))
    (hzD : (z : ℝ) ≤ (D : ℝ))
    (hσ : 0 < sourceSigma (D : ℝ) d)
    (hC : 0 < C) (hC145 : 0 ≤ C145)
    (hE : 0 ≤ errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d)) :
    caseISigmaZeroDirectRemainder S H N D C145 K d Δ ≤
      caseISourceOrderCoefficient (C145 / C) (D : ℝ) d *
        sigma12InheritedBudget S H N D z C K d Δ
          (sourceSigma (D : ℝ) d) := by
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD
  have hV := suzukiVProduct_mono_antitone S hzD
  have hexp : 0 ≤ Real.exp (Real.sqrt K) := (Real.exp_pos _).le
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
  have hVz : 0 ≤ suzukiVProduct S (z : ℝ) := (suzukiVProduct_pos S _).le
  unfold caseISigmaZeroDirectRemainder claim14_5Scale
    caseISourceOrderCoefficient sigma12InheritedBudget
  have hfront :
      C145 * suzukiVProduct S (D : ℝ) * Real.exp (Real.sqrt K) *
          errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
          (Real.log (D : ℝ)) ^ (-Δ) ≤
        C145 * suzukiVProduct S (z : ℝ) * Real.exp (Real.sqrt K) *
          errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
          (Real.log (D : ℝ)) ^ (-Δ) := by gcongr
  have hden :
      1 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) ≤
        1 / (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact mul_le_mul_of_nonneg_right hlllog hσ.le
  calc
    C145 * (suzukiVProduct S (D : ℝ) *
        (Real.exp (Real.sqrt K) /
          (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) *
        errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
        (Real.log (D : ℝ)) ^ (-Δ)) =
      (C145 * suzukiVProduct S (D : ℝ) * Real.exp (Real.sqrt K) *
        errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
        (Real.log (D : ℝ)) ^ (-Δ)) *
        (1 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) := by ring
    _ ≤ (C145 * suzukiVProduct S (z : ℝ) * Real.exp (Real.sqrt K) *
        errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
        (Real.log (D : ℝ)) ^ (-Δ)) *
        (1 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) := by
          gcongr
    _ ≤ (C145 * suzukiVProduct S (z : ℝ) * Real.exp (Real.sqrt K) *
        errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
        (Real.log (D : ℝ)) ^ (-Δ)) *
        (1 / (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d)) := by
          apply mul_le_mul_of_nonneg_left hden
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC145 hVz) hexp) hE) hL
    _ = (C145 / C /
          (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d)) *
        (C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
          (Real.log (D : ℝ)) ^ (-Δ) *
          errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d)) := by
          field_simp [ne_of_gt hC]

end MathlibNt.SieveTheory
