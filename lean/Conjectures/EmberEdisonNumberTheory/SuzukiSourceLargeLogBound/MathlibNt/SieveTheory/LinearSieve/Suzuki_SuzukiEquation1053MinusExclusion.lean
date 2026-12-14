import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma1028CommonMajorant
import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma1028FirstCrossing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1053MinusExclusion (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Equation1053

open Section10Lemma1028
open Section10Lemma1028FirstCrossing

set_option maxHeartbeats 800000 in
noncomputable def phiMinus (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  xiPhase ξ s - c * s

set_option maxHeartbeats 800000 in
noncomputable def psiMinus (r ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  phiMinus ξ c s - Real.log (r (s + 1))

set_option maxHeartbeats 800000 in
noncomputable def envelopeMinus (R ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  R s * Real.exp (phiMinus ξ c s)

set_option maxHeartbeats 800000 in
@[simp] lemma exp_neg_psiMinus
    {r ξ : ℝ → ℝ} {c t : ℝ} (hr : 0 < r (t + 1)) :
    Real.exp (-psiMinus r ξ c t) =
      r (t + 1) * Real.exp (-phiMinus ξ c t) := by
  rw [psiMinus, neg_sub, Real.exp_sub, Real.exp_log hr]
  rw [Real.exp_neg]
  rfl

set_option maxHeartbeats 800000 in
theorem pairing_zero_weighted_identity
    {R ξ : ℝ → ℝ} {β c s : ℝ} (h : FirstCrossingDDEApparatus R β)
    (hs : β < s)
    (hr : ∀ t ∈ Icc (s - 1) s, 0 < h.adjoint (t + 1)) :
    s * h.adjoint s * R s =
      ∫ t in s - 1..s,
        envelopeMinus R ξ c t * Real.exp (-psiMinus h.adjoint ξ c t) := by
  rw [h.pairing_zero s hs]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (s - 1) s := by
    simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using ht
  change h.adjoint (t + 1) * R t =
    envelopeMinus R ξ c t * Real.exp (-psiMinus h.adjoint ξ c t)
  rw [exp_neg_psiMinus (hr t ht')]
  dsimp [envelopeMinus]
  have hexp : Real.exp (phiMinus ξ c t) * Real.exp (-phiMinus ξ c t) = 1 := by
    rw [← Real.exp_add]
    simp
  symm
  calc
    R t * Real.exp (phiMinus ξ c t) *
        (h.adjoint (t + 1) * Real.exp (-phiMinus ξ c t)) =
      h.adjoint (t + 1) * R t *
        (Real.exp (phiMinus ξ c t) * Real.exp (-phiMinus ξ c t)) := by ring
    _ = h.adjoint (t + 1) * R t := by rw [hexp, mul_one]

end Section10Equation1053
