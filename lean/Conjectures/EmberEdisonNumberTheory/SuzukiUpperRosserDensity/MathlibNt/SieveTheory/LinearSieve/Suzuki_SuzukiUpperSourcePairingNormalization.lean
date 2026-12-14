import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiContinuousLowerFactorSecondInterval

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperSourcePairingNormalization (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval BigOperators
open SuzukiFiniteContinuousLayers

noncomputable section

noncomputable def suzukiUpperSourceP (s : ℝ) : ℝ :=
  if s ≤ 2 then suzukiLowerSieveAmplitude / s
  else suzukiContinuousUpperFactor s + suzukiContinuousLowerFactor s

noncomputable def suzukiUpperSourcePairing (p : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * p s * suzukiUpperSourceP s +
    ∫ t in (s - 1)..s, p (t + 1) * suzukiUpperSourceP t

@[simp] theorem suzukiUpperSourceP_of_le_two {s : ℝ} (hs : s ≤ 2) :
    suzukiUpperSourceP s = suzukiLowerSieveAmplitude / s := by
  simp [suzukiUpperSourceP, hs]

theorem suzukiUpperSourceP_of_two_lt {s : ℝ} (hs : 2 < s) :
    suzukiUpperSourceP s =
      2 + suzukiProposition118SourceTPlus s - suzukiContinuousLowerTail s := by
  rw [suzukiUpperSourceP]
  simp only [if_neg (not_le_of_gt hs), suzukiContinuousUpperFactor,
    suzukiContinuousLowerFactor, suzukiContinuousLowerTail]
  ring

theorem integral_upperAdjoint_shift_div_eq_sub
    {p : ℝ → ℝ}
    (hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt p (-p (t + 1) / t) t)
    (hint : IntervalIntegrable (fun t => p (t + 1) / t) volume 1 2) :
    (∫ t in (1 : ℝ)..2, p (t + 1) / t) = p 1 - p 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (-p) (p (t + 1) / t) t := by
    intro t ht
    simpa only [neg_div, neg_neg] using (hp t ht).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · change -p 2 - -p 1 = p 1 - p 2
    ring
  · exact hint

theorem suzukiUpperSourcePairing_two_eq_amplitude_mul_adjoint_one
    {p : ℝ → ℝ}
    (hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt p (-p (t + 1) / t) t)
    (hint : IntervalIntegrable (fun t => p (t + 1) / t) volume 1 2) :
    suzukiUpperSourcePairing p 2 = suzukiLowerSieveAmplitude * p 1 := by
  unfold suzukiUpperSourcePairing
  rw [show (2 : ℝ) - 1 = 1 by norm_num,
    suzukiUpperSourceP_of_le_two (by norm_num : (2 : ℝ) ≤ 2)]
  have hIntegral :
      (∫ t in (1 : ℝ)..2, p (t + 1) * suzukiUpperSourceP t) =
        suzukiLowerSieveAmplitude * ∫ t in (1 : ℝ)..2, p (t + 1) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    rw [suzukiUpperSourceP_of_le_two ht.2]
    ring
  rw [hIntegral, integral_upperAdjoint_shift_div_eq_sub hp hint]
  ring

theorem suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_upperPairing
    {p : ℝ → ℝ}
    (hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt p (-p (t + 1) / t) t)
    (hint : IntervalIntegrable (fun t => p (t + 1) / t) volume 1 2)
    (hpair : suzukiUpperSourcePairing p 2 = 2)
    (hpone : p 1 = Real.exp (-Real.eulerMascheroniConstant)) :
    suzukiLowerSieveAmplitude =
      2 * Real.exp Real.eulerMascheroniConstant := by
  rw [suzukiUpperSourcePairing_two_eq_amplitude_mul_adjoint_one hp hint,
    hpone] at hpair
  have hexp : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  apply (mul_right_cancel₀ hexp)
  rw [hpair]
  rw [mul_assoc, ← Real.exp_add]
  simp

end

end MathlibNt.SieveTheory
