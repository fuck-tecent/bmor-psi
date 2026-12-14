import Mathlib
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.Units
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.Primorial
import Mathlib.Probability.Moments.Variance
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack01
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack02
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 7 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
Third-party copyright notices of the segments in this file:
  Copyright 2026 The Formal Conjectures Authors.
  Copyright (c) 2026 Axiom Math. All rights reserved.
-/

-- Source: Erdos287/BesselOrder/RealSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselOrder

noncomputable section

open BesselSeries
open scoped Topology

def realR (x z : ℝ) : ℝ := (R x z).re

lemma conj_R (x z : ℝ) : starRingEnd ℂ (R x z) = R x z := by
  rw [R, remainder, Complex.conj_tsum]
  apply tsum_congr
  intro n
  have ht : starRingEnd ℂ (2 : ℂ) = 2 := by
    exact map_ofNat (starRingEnd ℂ) 2
  simp [term, orderProduct, ht]

lemma R_eq_ofReal (x z : ℝ) : R x z = (realR x z : ℂ) := by
  have h := congrArg Complex.im (conj_R x z)
  have hi : (R x z).im = 0 := by
    simp only [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rfl
  · simpa using hi

lemma abs_realR_le {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) : |realR x z| ≤ x ^ 2 :=
  (Complex.abs_re_le_norm _).trans (norm_R_le hx hx' (by simpa using hz))

lemma hasDerivAt_realR {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) :
    HasDerivAt (realR x) (deriv (R x) (z : ℂ)).re z := by
  have h := hasDerivAt_R hx hx' (z := (z : ℂ)) (by simpa using hz)
  change HasDerivAt (fun y : ℝ ↦ (R x (y : ℂ)).re) _ z
  rw [h.deriv]
  convert! h.real_of_complex using 1

lemma abs_deriv_realR_le {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) : |deriv (realR x) z| ≤ 3 * x ^ 2 := by
  rw [(hasDerivAt_realR hx hx' hz).deriv]
  exact (Complex.abs_re_le_norm _).trans (norm_deriv_R_le hx hx' (by simpa using hz))

def J (x z : ℝ) : ℝ := (x / 2) ^ z / Real.Gamma (z + 1) * (1 + realR x z)

lemma besselJ_eq_ofReal {x z : ℝ} (hx : 0 ≤ x) (hz : -(1 / 4 : ℝ) ≤ z) :
    Complex.besselJ z x = (J x z : ℂ) := by
  rw [besselJ_eq (by simpa using hz), R_eq_ofReal]
  have hpow := Complex.ofReal_cpow (show 0 ≤ x / 2 by positivity) z
  push_cast at hpow
  rw [← hpow]
  simp only [J, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one]
  rw [show (z : ℂ) + 1 = ((z + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]

lemma one_add_realR_pos {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) : 0 < 1 + realR x z := by
  have h := (abs_le.mp (abs_realR_le hx hx' hz)).1
  have hsq := small_argument_sq hx hx'
  linarith

lemma J_pos {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) : 0 < J x z :=
  mul_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith)))
    (one_add_realR_pos hx.le hx' hz)

def logJ (x z : ℝ) : ℝ :=
  z * Real.log (x / 2) - logGamma (z + 1) + Real.log (1 + realR x z)

lemma exp_logJ {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) : Real.exp (logJ x z) = J x z := by
  rw [logJ, Real.exp_add, Real.exp_sub, logGamma, Real.exp_log
    (Real.Gamma_pos_of_pos (by linarith)), Real.exp_log (one_add_realR_pos hx.le hx' hz)]
  rw [J, Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm z (Real.log (x / 2))]

lemma hasDerivAt_logJ {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) :
    HasDerivAt (logJ x)
      (Real.log (x / 2) - psi (z + 1) + deriv (realR x) z / (1 + realR x z)) z := by
  have hr := (hasDerivAt_realR hx.le hx' hz)
  have hr' : HasDerivAt (realR x) (deriv (realR x) z) z := hr.differentiableAt.hasDerivAt
  have hg := (differentiableAt_logGamma (s := z + 1) (by linarith)).hasDerivAt.comp z
    ((hasDerivAt_id z).add_const 1)
  have hl := ((hr'.const_add 1).log (one_add_realR_pos hx.le hx' hz).ne')
  change HasDerivAt (fun y : ℝ ↦ y * Real.log (x / 2) - logGamma (y + 1) +
    Real.log (1 + realR x y)) _ z
  convert! (((hasDerivAt_id z).mul_const (Real.log (x / 2))).sub hg).add hl using 1
  simp [psi]

end
end Erdos287.BesselOrder
end

-- Source: Erdos287/BesselOrder/Difference.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselOrder

noncomputable section

open BesselSeries
open scoped Topology

lemma log_argument_le_neg_four {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    Real.log (x / 2) ≤ -4 := by
  have he : Real.exp 4 ≤ (200 : ℝ) := by
    calc
      Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
      _ ≤ 200 := by norm_num
  have hq : (200 : ℝ) ≤ 2 / x := (le_div_iff₀ hx).mpr (by linarith)
  have hl := Real.log_le_log (Real.exp_pos 4) (he.trans hq)
  rw [Real.log_exp] at hl
  rw [Real.log_div (by norm_num) hx.ne'] at hl
  rw [Real.log_div hx.ne' (by norm_num)]
  linarith

lemma remainder_logSlope_le_half {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) : deriv (realR x) z / (1 + realR x z) ≤ 1 / 2 := by
  apply (div_le_iff₀ (one_add_realR_pos hx hx' hz)).mpr
  have hr := (abs_le.mp (abs_realR_le hx hx' hz)).1
  have hd := (abs_le.mp (abs_deriv_realR_le hx hx' hz)).2
  have hsq := small_argument_sq hx hx'
  nlinarith

theorem deriv_logJ_le_neg_half {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) (hz' : z ≤ 1 / 4) : deriv (logJ x) z ≤ -(1 / 2 : ℝ) := by
  rw [(hasDerivAt_logJ hx hx' hz).deriv]
  have hl := log_argument_le_neg_four hx hx'
  have hg := (abs_le.mp (abs_psi_one_add_le_three hz hz')).1
  have hr := remainder_logSlope_le_half hx.le hx' hz
  rw [add_comm 1 z] at hg
  linarith

lemma antitoneOn_logJ_add_half {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    AntitoneOn (fun z : ℝ ↦ logJ x z + z / 2) (Set.Icc (-(1 / 4)) (1 / 4)) := by
  let D : Set ℝ := Set.Icc (-(1 / 4)) (1 / 4)
  have hd : ∀ z ∈ D, HasDerivAt (fun z : ℝ ↦ logJ x z + z / 2)
      (deriv (logJ x) z + 1 / 2) z := by
    intro z hz
    have hlog := (hasDerivAt_logJ hx hx' hz.1).differentiableAt.hasDerivAt
    convert! hlog.add ((hasDerivAt_id z).div_const 2) using 1
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd z (interior_subset hz)).hasDerivWithinAt)
  intro z hz
  have h := deriv_logJ_le_neg_half hx hx' (interior_subset hz).1 (interior_subset hz).2
  linarith

theorem J_order_comparison {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    J x (2 * r) ≤ Real.exp (-2 * r) * J x (-2 * r) := by
  have hlo : -(1 / 4 : ℝ) ≤ -2 * r := by linarith
  have hhi : 2 * r ≤ (1 / 4 : ℝ) := by linarith
  have h := antitoneOn_logJ_add_half hx hx'
    (show -2 * r ∈ Set.Icc (-(1 / 4)) (1 / 4) from ⟨hlo, by linarith⟩)
    (show 2 * r ∈ Set.Icc (-(1 / 4)) (1 / 4) from ⟨by linarith, hhi⟩)
    (by linarith : -2 * r ≤ 2 * r)
  have hexp := Real.exp_le_exp.mpr (show logJ x (2 * r) ≤ -2 * r + logJ x (-2 * r) by linarith)
  rw [Real.exp_add, exp_logJ hx hx' (by linarith), exp_logJ hx hx' hlo] at hexp
  exact hexp

lemma J_negative_order_lower {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    (2 / x) ^ (2 * r) / 4 ≤ J x (-2 * r) := by
  have hz : -(1 / 4 : ℝ) ≤ -2 * r := by linarith
  have hg : Real.Gamma (-2 * r + 1) ≤ 2 := Gamma_le_two (by linarith) (by linarith)
  have hgp : 0 < Real.Gamma (-2 * r + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hrlo := (abs_le.mp (abs_realR_le hx.le hx' hz)).1
  have hsq := small_argument_sq hx.le hx'
  have hpow : (x / 2) ^ (-2 * r) = (2 / x) ^ (2 * r) := by
    rw [show -2 * r = -(2 * r) by ring, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  rw [J, hpow]
  have hp : 0 < (2 / x) ^ (2 * r) := Real.rpow_pos_of_pos (by positivity) _
  calc
    (2 / x) ^ (2 * r) / 4 = ((2 / x) ^ (2 * r) / 2) * (1 / 2) := by ring
    _ ≤ (2 / x) ^ (2 * r) / Real.Gamma (-2 * r + 1) * (1 + realR x (-2 * r)) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left hp.le hgp hg
      · linarith
      · norm_num
      · positivity

theorem J_order_difference_lower {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    (2 / x) ^ (2 * r) * (1 - Real.exp (-2 * r)) / 4 ≤
      J x (-2 * r) - J x (2 * r) := by
  have hcomp := J_order_comparison hx hx' hr hr'
  have hlo := J_negative_order_lower hx hx' hr hr'
  have he : Real.exp (-2 * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr he)
  nlinarith

lemma one_sub_exp_neg_two_mul_ge {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    r ≤ 1 - Real.exp (-2 * r) := by
  have he := Real.add_one_le_exp (2 * r)
  have hp : 0 < 1 + 2 * r := by linarith
  have hi : Real.exp (-2 * r) ≤ 1 / (1 + 2 * r) := by
    rw [show -2 * r = -(2 * r) by ring, Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le hp
    linarith
  have hq : 1 / (1 + 2 * r) ≤ 1 - r := (div_le_iff₀ hp).mpr (by nlinarith)
  linarith

theorem J_order_difference_lower_linear {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    r * (2 / x) ^ (2 * r) / 4 ≤ J x (-2 * r) - J x (2 * r) := by
  have h := J_order_difference_lower hx hx' hr hr'
  have hp : 0 < (2 / x) ^ (2 * r) := Real.rpow_pos_of_pos (by positivity) _
  have hm := mul_le_mul_of_nonneg_left (one_sub_exp_neg_two_mul_ge hr hr') hp.le
  nlinarith

theorem nAtive_besselJ_order_difference_lower {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    (2 / x) ^ (2 * r) * (1 - Real.exp (-2 * r)) / 4 ≤
      (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x).re := by
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 4 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 4 : ℝ) ≤ 2 * r)]
  simpa using J_order_difference_lower hx hx' hr hr'

theorem nAtive_besselJ_order_difference_lower_scale {x r Y : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hr : 0 ≤ r) (hr' : r ≤ 7 / 64)
    (hY : 0 ≤ Y) (hYx : Y * x ≤ 2) :
    r * Y ^ (2 * r) / 4 ≤
      (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x).re := by
  have hp : Y ^ (2 * r) ≤ (2 / x) ^ (2 * r) :=
    Real.rpow_le_rpow hY ((le_div_iff₀ hx).mpr hYx) (by positivity)
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 4 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 4 : ℝ) ≤ 2 * r)]
  have h := J_order_difference_lower_linear hx hx' hr hr'
  have hm := mul_le_mul_of_nonneg_left hp hr
  simp only [Complex.sub_re, Complex.ofReal_re]
  linarith

theorem nAtive_besselJ_order_difference_pos {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    0 < (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x).re := by
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 4 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 4 : ℝ) ≤ 2 * r)]
  simp only [Complex.sub_re, Complex.ofReal_re]
  exact lt_of_lt_of_le (by positivity : 0 < r * (2 / x) ^ (2 * r) / 4)
    (J_order_difference_lower_linear hx hx' hr.le hr')

end
end Erdos287.BesselOrder
end

-- Source: Erdos287/Groups.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

end Erdos287
end

-- Source: Erdos287/Moments.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

noncomputable section

end

end Erdos287
end

-- Source: Erdos287/Threshold.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

def sieveDimension : ℕ := 26 * 2 ^ 16000000

def thresholdForDimension (k : ℕ) : ℕ := 2 ^ (2 ^ (1024 * k ^ 8))

def M26 : ℕ := thresholdForDimension sieveDimension

end Erdos287
end

-- Source: Erdos287/ThresholdBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

seal sieveDimension M26

theorem sieveDimension_ge_26 : 26 ≤ sieveDimension := by
  have hpow : 1 ≤ (2 : ℕ) ^ 16000000 := one_le_pow₀ (by norm_num)
  unfold sieveDimension
  omega

private theorem pkc61fb4_two_pow_le_thresholdForDimension (k e : ℕ)
    (he : e ≤ 2 ^ (1024 * k ^ 8)) : 2 ^ e ≤ thresholdForDimension k := by
  unfold thresholdForDimension
  exact Nat.pow_le_pow_right (n := 2) (by decide) he

end Erdos287
end

-- Source: Erdos287/KernelParameters.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

noncomputable section

def sieveLambda : ℝ := Real.log sieveDimension

theorem sieveDimension_cast : (sieveDimension : ℝ) = 26 * (2 : ℝ) ^ 16000000 := by
  simp only [sieveDimension, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

end

end Erdos287
end

-- Source: Erdos287/KernelIntegrals/OneDimensional.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory Set

def g (y : ℝ) : ℝ := 1 / (1 + y)

def mass (k : ℝ) : ℝ := 1 - 1 / k

lemma continuousOn_g {k : ℝ} (_hk : 1 ≤ k) : ContinuousOn g (Icc 0 (k - 1)) := by
  apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
  intro y hy
  change 1 + y ≠ 0
  linarith [hy.1]

lemma integrable_g {k : ℝ} (hk : 1 ≤ k) :
    IntervalIntegrable g volume 0 (k - 1) :=
  (continuousOn_g hk).intervalIntegrable_of_Icc (by linarith)

lemma integrable_g_sq {k : ℝ} (hk : 1 ≤ k) :
    IntervalIntegrable (fun y ↦ g y ^ 2) volume 0 (k - 1) :=
  ((continuousOn_g hk).pow 2).intervalIntegrable_of_Icc (by linarith)

theorem integral_g {k : ℝ} (hk : 1 ≤ k) :
    (∫ y in 0..k - 1, g y) = Real.log k := by
  unfold g
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ 1 / x) 1]
  simpa using integral_one_div_of_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < k)

theorem integral_g_sq {k : ℝ} (hk : 1 ≤ k) :
    (∫ y in 0..k - 1, g y ^ 2) = mass k := by
  have hint := integrable_g_sq hk
  have hderiv : ∀ y ∈ uIcc 0 (k - 1),
      HasDerivAt (fun y : ℝ ↦ -(1 / (1 + y))) (g y ^ 2) y := by
    intro y hy
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ k - 1)] at hy
    have hne : 1 + y ≠ 0 := by linarith [hy.1]
    convert (((hasDerivAt_id y).const_add 1).inv hne).neg using 1
    · funext x
      simp
    · simp [g]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [mass]
  ring

theorem integral_y_mul_g_sq {k : ℝ} (hk : 1 ≤ k) :
    (∫ y in 0..k - 1, y * g y ^ 2) = Real.log k - mass k := by
  have heq : ∀ y ∈ uIcc 0 (k - 1), y * g y ^ 2 = g y - g y ^ 2 := by
    intro y hy
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ k - 1)] at hy
    have hne : 1 + y ≠ 0 := by linarith [hy.1]
    dsimp [g]
    field_simp
    ring
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_sub (integrable_g hk) (integrable_g_sq hk),
    integral_g hk, integral_g_sq hk]

theorem integral_y_sq_mul_g_sq {k : ℝ} (hk : 1 ≤ k) :
    (∫ y in 0..k - 1, y ^ 2 * g y ^ 2) = k - 1 / k - 2 * Real.log k := by
  have heq : ∀ y ∈ uIcc 0 (k - 1),
      y ^ 2 * g y ^ 2 = 1 - 2 * g y + g y ^ 2 := by
    intro y hy
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ k - 1)] at hy
    have hne : 1 + y ≠ 0 := by linarith [hy.1]
    dsimp [g]
    field_simp
    ring
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_add
      ((intervalIntegrable_const).sub ((integrable_g hk).const_mul 2))
      (integrable_g_sq hk),
    intervalIntegral.integral_sub intervalIntegrable_const ((integrable_g hk).const_mul 2),
    intervalIntegral.integral_const_mul, integral_g hk, integral_g_sq hk]
  simp [mass]
  ring

lemma mass_pos {k : ℝ} (hk : 1 < k) : 0 < mass k := by
  dsimp [mass]
  have : 1 / k < 1 := (div_lt_one (by linarith)).mpr hk
  linarith

def density (k y : ℝ) : ℝ := g y ^ 2 / mass k

theorem integral_density {k : ℝ} (hk : 1 < k) :
    (∫ y in 0..k - 1, density k y) = 1 := by
  simp only [density, intervalIntegral.integral_div, integral_g_sq hk.le]
  exact div_self (ne_of_gt (mass_pos hk))

theorem mean_density {k : ℝ} (hk : 1 < k) :
    (∫ y in 0..k - 1, y * density k y) = Real.log k / mass k - 1 := by
  simp_rw [density, ← mul_div_assoc]
  rw [intervalIntegral.integral_div, integral_y_mul_g_sq hk.le, sub_div,
    div_self (ne_of_gt (mass_pos hk))]

theorem secondMoment_density {k : ℝ} (hk : 1 < k) :
    (∫ y in 0..k - 1, y ^ 2 * density k y) =
      (k - 1 / k - 2 * Real.log k) / mass k := by
  simp_rw [density, ← mul_div_assoc]
  rw [intervalIntegral.integral_div, integral_y_sq_mul_g_sq hk.le]

theorem secondMoment_density_le {k : ℝ} (hk : 1 < k) :
    (∫ y in 0..k - 1, y ^ 2 * density k y) ≤ k := by
  rw [secondMoment_density hk]
  apply (div_le_iff₀ (mass_pos hk)).mpr
  have hlog : 1 - 1 / k ≤ Real.log k := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 / k by positivity)
    rw [Real.log_div (by norm_num) (ne_of_gt (by linarith : 0 < k))] at h
    simpa using (show 1 - 1 / k ≤ Real.log k by simpa using (neg_le_neg h))
  dsimp [mass]
  have hkn : k ≠ 0 := ne_of_gt (by linarith : 0 < k)
  have hmul : k * (1 - 1 / k) = k - 1 := by field_simp
  rw [hmul]
  have hinv : 1 / k ≤ 1 := (div_le_one (by linarith)).mpr hk.le
  linarith

end

end Erdos287.KernelIntegrals
end

-- Source: Erdos287/KernelIntegrals/UniformAverage.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory Set
open scoped ContDiff

def uniformAverage (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in x - a..x, f t) / a

def averageIterate (a : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => uniformAverage a (averageIterate a f n)

theorem hasDerivAt_primitive {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in 0..x, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt

theorem contDiff_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t in 0..x, f t) := by
  apply contDiff_infty_iff_deriv.mpr
  constructor
  · exact fun x ↦ (hasDerivAt_primitive hf.continuous x).differentiableAt
  · have heq : deriv (fun x ↦ ∫ t in 0..x, f t) = f :=
      funext fun x ↦ (hasDerivAt_primitive hf.continuous x).deriv
    rw [heq]
    exact hf

theorem uniformAverage_primitive {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    uniformAverage a f =
      fun x ↦ ((∫ t in 0..x, f t) - ∫ t in 0..x - a, f t) / a := by
  funext x
  rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rfl

theorem uniformAverage_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (uniformAverage a f) := by
  rw [uniformAverage_primitive hf.continuous]
  exact ((contDiff_primitive hf).sub ((contDiff_primitive hf).comp
    (contDiff_id.sub contDiff_const))).div_const a

theorem uniformAverage_deriv {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    deriv (uniformAverage a f) x = (f x - f (x - a)) / a := by
  rw [uniformAverage_primitive hf]
  convert ((hasDerivAt_primitive hf x).sub
    ((hasDerivAt_primitive hf (x - a)).comp x ((hasDerivAt_id x).sub_const a))).div_const a |>.deriv using 1 <;> simp

theorem averageIterate_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (averageIterate a f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact uniformAverage_contDiff ih a

theorem averageIterate_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (n : ℕ) :
    deriv (averageIterate a f (n + 1)) =
      fun x ↦ (averageIterate a f n x - averageIterate a f n (x - a)) / a := by
  funext x
  exact uniformAverage_deriv (averageIterate_contDiff hf a n).continuous a x

theorem averageIterate_iteratedDeriv_succ {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (n j : ℕ) (x : ℝ) :
    iteratedDeriv (j + 1) (averageIterate a f (n + 1)) x =
      (iteratedDeriv j (averageIterate a f n) x -
        iteratedDeriv j (averageIterate a f n) (x - a)) / a := by
  rw [iteratedDeriv_succ', averageIterate_deriv hf a n, iteratedDeriv_div_const]
  have hf' : ContDiffAt ℝ j (averageIterate a f n) x :=
    ((averageIterate_contDiff hf a n).of_le (by simp)).contDiffAt
  have hg' : ContDiffAt ℝ j (fun z ↦ averageIterate a f n (z - a)) x :=
    (((averageIterate_contDiff hf a n).comp (contDiff_id.sub contDiff_const)).of_le (by simp)).contDiffAt
  rw [iteratedDeriv_fun_sub hf' hg']
  rw [iteratedDeriv_comp_sub_const]

theorem uniformAverage_bounds {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : 0 < a)
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ 1) (x : ℝ) :
    0 ≤ uniformAverage a f x ∧ uniformAverage a f x ≤ 1 := by
  constructor
  · apply div_nonneg _ ha.le
    exact intervalIntegral.integral_nonneg (by linarith) (fun t _ ↦ hlo t)
  · apply (div_le_one ha).mpr
    calc
      (∫ t in x - a..x, f t) ≤ ∫ t in x - a..x, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _) intervalIntegrable_const
          (fun t _ ↦ hhi t)
      _ = a := by simp

theorem averageIterate_bounds {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : 0 < a)
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ 1) (n : ℕ) (x : ℝ) :
    0 ≤ averageIterate a f n x ∧ averageIterate a f n x ≤ 1 := by
  induction n generalizing x with
  | zero => exact ⟨hlo x, hhi x⟩
  | succ n ih =>
    exact uniformAverage_bounds (averageIterate_contDiff hf a n).continuous ha
      (fun x ↦ (ih x).1) (fun x ↦ (ih x).2) x

theorem averageIterate_derivative_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : 0 < a)
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ 1) (n j : ℕ) (hj : j ≤ n) (x : ℝ) :
    |iteratedDeriv j (averageIterate a f n) x| ≤ (2 / a) ^ j := by
  induction n generalizing j x with
  | zero =>
    have : j = 0 := by omega
    subst j
    simpa [averageIterate, abs_of_nonneg (hlo x)] using hhi x
  | succ n ih =>
    cases j with
    | zero =>
      have hb := averageIterate_bounds hf ha hlo hhi (n + 1) x
      simpa [abs_of_nonneg hb.1] using hb.2
    | succ j =>
      rw [averageIterate_iteratedDeriv_succ hf, abs_div, abs_of_pos ha]
      calc
        _ ≤ (|iteratedDeriv j (averageIterate a f n) x| +
            |iteratedDeriv j (averageIterate a f n) (x - a)|) / a :=
          div_le_div_of_nonneg_right (abs_sub _ _) ha.le
        _ ≤ ((2 / a) ^ j + (2 / a) ^ j) / a :=
          div_le_div_of_nonneg_right (add_le_add (ih j (by omega) x) (ih j (by omega) (x - a))) ha.le
        _ = (2 / a) ^ (j + 1) := by rw [pow_succ]; ring

theorem uniformAverage_fixed_interval {f : ℝ → ℝ} (a x : ℝ) :
    uniformAverage a f x = (∫ t in 0..a, f (x - t)) / a := by
  rw [intervalIntegral.integral_comp_sub_left]
  simp [uniformAverage]

theorem uniformAverage_antitone {f : ℝ → ℝ} (hf : Continuous f) (hmono : Antitone f)
    {a : ℝ} (ha : 0 < a) : Antitone (uniformAverage a f) := by
  intro x y hxy
  rw [uniformAverage_fixed_interval, uniformAverage_fixed_interval]
  apply div_le_div_of_nonneg_right _ ha.le
  apply intervalIntegral.integral_mono_on ha.le
    ((hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    ((hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
  intro t _
  exact hmono (sub_le_sub_right hxy t)

theorem averageIterate_antitone {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hmono : Antitone f)
    {a : ℝ} (ha : 0 < a) (n : ℕ) : Antitone (averageIterate a f n) := by
  induction n with
  | zero => exact hmono
  | succ n ih => exact uniformAverage_antitone (averageIterate_contDiff hf a n).continuous ih ha

theorem averageIterate_eq_one_left {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hleft : ∀ x ≤ b, f x = 1) (n : ℕ) {x : ℝ} (hx : x ≤ b) :
    averageIterate a f n x = 1 := by
  induction n generalizing x with
  | zero => exact hleft x hx
  | succ n ih =>
    unfold averageIterate uniformAverage
    have heq : (∫ t in x - a..x, averageIterate a f n t) = ∫ _t in x - a..x, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : x - a ≤ x)] at ht
      exact ih (ht.2.trans hx)
    rw [heq]
    simp [ne_of_gt ha]

theorem averageIterate_eq_zero_right {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hright : ∀ x, b ≤ x → f x = 0) (n : ℕ) {x : ℝ} (hx : b + n * a ≤ x) :
    averageIterate a f n x = 0 := by
  induction n generalizing x with
  | zero => exact hright x (by simpa using hx)
  | succ n ih =>
    unfold averageIterate uniformAverage
    have heq : (∫ t in x - a..x, averageIterate a f n t) = ∫ _t in x - a..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : x - a ≤ x)] at ht
      apply ih
      push_cast at hx
      linarith [ht.1]
    rw [heq]
    simp

def transitionSeed (x : ℝ) : ℝ := 1 - Real.smoothTransition (4 * x - 1)

theorem transitionSeed_contDiff : ContDiff ℝ ∞ transitionSeed :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem transitionSeed_nonneg (x : ℝ) : 0 ≤ transitionSeed x :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem transitionSeed_le_one (x : ℝ) : transitionSeed x ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem transitionSeed_antitone : Antitone transitionSeed := by
  intro x y hxy
  apply sub_le_sub_left
  exact Real.smoothTransition.monotone (by linarith)

def cutoffWidth (r : ℕ) : ℝ := 1 / (2 * (r + 1 : ℕ))

def averagedCutoff (r : ℕ) : ℝ → ℝ :=
  averageIterate (cutoffWidth r) transitionSeed (r + 1)

theorem cutoffWidth_pos (r : ℕ) : 0 < cutoffWidth r := by unfold cutoffWidth; positivity

theorem averagedCutoff_bounds (r : ℕ) (x : ℝ) :
    0 ≤ averagedCutoff r x ∧ averagedCutoff r x ≤ 1 :=
  averageIterate_bounds transitionSeed_contDiff (cutoffWidth_pos r)
    transitionSeed_nonneg transitionSeed_le_one (r + 1) x

theorem averagedCutoff_contDiff (r : ℕ) : ContDiff ℝ ∞ (averagedCutoff r) :=
  averageIterate_contDiff transitionSeed_contDiff _ _

theorem averagedCutoff_antitone (r : ℕ) : Antitone (averagedCutoff r) :=
  averageIterate_antitone transitionSeed_contDiff transitionSeed_antitone (cutoffWidth_pos r) _

theorem averagedCutoff_eq_one {r : ℕ} {x : ℝ} (hx : x ≤ 0) : averagedCutoff r x = 1 := by
  apply averageIterate_eq_one_left (cutoffWidth_pos r) (b := 1 / 4)
  · intro t ht
    simp [transitionSeed, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t - 1 ≤ 0)]
  · linarith

theorem averagedCutoff_eq_zero {r : ℕ} {x : ℝ} (hx : 1 ≤ x) : averagedCutoff r x = 0 := by
  apply averageIterate_eq_zero_right (cutoffWidth_pos r) (b := 1 / 2)
  · intro t ht
    simp [transitionSeed, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * t - 1)]
  · have heq : (r + 1 : ℝ) * cutoffWidth r = 1 / 2 := by
      unfold cutoffWidth
      push_cast
      field_simp
    simpa only [Nat.cast_add, Nat.cast_one, heq, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] using hx

theorem averagedCutoff_derivative_bound (r j : ℕ) (hj : j ≤ r + 1) (x : ℝ) :
    |iteratedDeriv j (averagedCutoff r) x| ≤ (4 * (r : ℝ) + 4) ^ j := by
  have h := averageIterate_derivative_bound transitionSeed_contDiff (cutoffWidth_pos r)
    transitionSeed_nonneg transitionSeed_le_one (r + 1) j hj x
  have heq : 2 / cutoffWidth r = 4 * (r : ℝ) + 4 := by
    unfold cutoffWidth
    push_cast
    field_simp
    ring
  simpa only [averagedCutoff, heq] using h

end

end Erdos287.KernelIntegrals
end

-- Source: Erdos287/KernelIntegrals/Probability.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory ProbabilityTheory Set

def coordMeasure (k : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 (k - 1))).withDensity (fun y ↦ ENNReal.ofReal (density k y))

lemma measurable_density (k : ℝ) : Measurable (density k) := by
  unfold density g
  fun_prop

lemma density_nonneg {k : ℝ} (hk : 1 < k) (y : ℝ) : 0 ≤ density k y :=
  div_nonneg (sq_nonneg _) (mass_pos hk).le

theorem coordMeasure_probability {k : ℝ} (hk : 1 < k) :
    IsProbabilityMeasure (coordMeasure k) := by
  have hi : Integrable (density k) (volume.restrict (Ioc 0 (k - 1))) :=
    (integrable_g_sq hk.le).1.div_const (mass k)
  constructor
  rw [coordMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (density_nonneg hk))]
  rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ k - 1),
    integral_density hk]
  norm_num

theorem integral_coordMeasure {k : ℝ} (hk : 1 < k) (f : ℝ → ℝ) :
    (∫ y, f y ∂coordMeasure k) = ∫ y in 0..k - 1, density k y * f y := by
  rw [coordMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_density k).ennreal_ofReal]
  · simp_rw [ENNReal.toReal_ofReal (density_nonneg hk _), smul_eq_mul]
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ k - 1)]
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

theorem mean_coordMeasure {k : ℝ} (hk : 1 < k) :
    (∫ y, y ∂coordMeasure k) = Real.log k / mass k - 1 := by
  rw [integral_coordMeasure hk]
  simpa [mul_comm] using mean_density hk

theorem secondMoment_coordMeasure {k : ℝ} (hk : 1 < k) :
    (∫ y, y ^ 2 ∂coordMeasure k) ≤ k := by
  rw [integral_coordMeasure hk]
  simpa [mul_comm] using secondMoment_density_le hk

theorem integrable_coordMeasure {k : ℝ} (hk : 1 < k) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (k - 1))) : Integrable f (coordMeasure k) := by
  rw [coordMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_density k).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density_nonneg hk _), smul_eq_mul]
  exact (((((continuousOn_g hk.le).pow 2).div_const (mass k)).mul hf).integrableOn_Icc).mono_set
    Ioc_subset_Icc_self

theorem memLp_coordMeasure {k : ℝ} (hk : 1 < k) : MemLp id 2 (coordMeasure k) := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  exact integrable_coordMeasure hk (continuousOn_id.pow 2)

theorem variance_coordMeasure_le {k : ℝ} (hk : 1 < k) :
    variance id (coordMeasure k) ≤ k := by
  let := coordMeasure_probability hk
  exact (variance_le_expectation_sq measurable_id.aestronglyMeasurable).trans
    (secondMoment_coordMeasure hk)

theorem mean_coordMeasure_le_log {k : ℝ} (hk : 1 < k) :
    (∫ y, y ∂coordMeasure k) ≤ Real.log k := by
  rw [mean_coordMeasure hk]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < k by linarith)
  have hkn : k ≠ 0 := ne_of_gt (by linarith : 0 < k)
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ (mass_pos hk)).mpr
  dsimp [mass]
  field_simp
  nlinarith

def rectangleMeasure (ι : Type*) [Fintype ι] (k : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ ↦ coordMeasure k

def coordinateSum {ι : Type*} [Fintype ι] (h : ℝ) (y : ι → ℝ) : ℝ :=
  h * ∑ i, y i

theorem rectangleMeasure_probability {ι : Type*} [Fintype ι] {k : ℝ} (hk : 1 < k) :
    IsProbabilityMeasure (rectangleMeasure ι k) := by
  let := coordMeasure_probability hk
  unfold rectangleMeasure
  infer_instance

theorem memLp_eval {ι : Type*} [Fintype ι] {k : ℝ} (hk : 1 < k) (i : ι) :
    MemLp (fun y : ι → ℝ ↦ y i) 2 (rectangleMeasure ι k) := by
  let := coordMeasure_probability hk
  exact (memLp_coordMeasure hk).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ coordMeasure k) i)

theorem mean_coordinateSum {ι : Type*} [Fintype ι] {k : ℝ} (hk : 1 < k) (h : ℝ) :
    (∫ y, coordinateSum (ι := ι) h y ∂rectangleMeasure ι k) =
      h * Fintype.card ι * (Real.log k / mass k - 1) := by
  let := coordMeasure_probability hk
  let := rectangleMeasure_probability (ι := ι) hk
  unfold coordinateSum
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ ↦ (memLp_eval hk i).integrable (by norm_num))]
  simp only [rectangleMeasure, integral_eval, mean_coordMeasure hk, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

theorem variance_coordinateSum_le {ι : Type*} [Fintype ι] {k : ℝ} (hk : 1 < k) (h : ℝ) :
    variance (coordinateSum (ι := ι) h) (rectangleMeasure ι k) ≤
      h ^ 2 * Fintype.card ι * k := by
  let := coordMeasure_probability hk
  have heq : (fun y : ι → ℝ ↦ ∑ i, y i) = ∑ i : ι, (fun y : ι → ℝ ↦ id (y i)) := by
    ext y
    simp
  unfold coordinateSum
  rw [variance_const_mul, rectangleMeasure, heq,
    variance_sum_pi (fun _ : ι ↦ memLp_coordMeasure hk)]
  calc
    h ^ 2 * ∑ _ : ι, variance id (coordMeasure k) ≤ h ^ 2 * ∑ _ : ι, k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ variance_coordMeasure_le hk)
        (sq_nonneg _)
    _ = h ^ 2 * Fintype.card ι * k := by simp; ring

def kernelScale (k δ : ℝ) : ℝ := 9 * δ / (10 * k * Real.log k)

lemma kernelScale_pos {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) : 0 < kernelScale k δ := by
  unfold kernelScale
  positivity [Real.log_pos hk]

end

end Erdos287.KernelIntegrals
end

-- Source: Erdos287/KernelIntegrals/Rectangle.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory Set

def boxMeasure (ι : Type*) [Fintype ι] (k h : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ ↦ volume.restrict (Ioc 0 (h * (k - 1)))

def rectangleTensor {ι : Type*} [Fintype ι] (h : ℝ) (y : ι → ℝ) : ℝ :=
  ∏ i, g (y i / h)

end

end Erdos287.KernelIntegrals
end

-- Source: Erdos287/KernelIntegrals/ProductDensity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory Set

end

end Erdos287.KernelIntegrals
end

-- Source: Erdos287/KernelIntegrals/SmoothGrid.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory Set

local instance (α : Type*) : DecidableEq α := Classical.decEq α
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def kernelDerivativeOrder : ℕ := 60 * sieveDimension + 60

def chi : ℝ → ℝ := averagedCutoff kernelDerivativeOrder

seal kernelDerivativeOrder chi
lemma chi_nonneg (y : ℝ) : 0 ≤ chi y := by rw [chi]; exact (averagedCutoff_bounds _ _).1
lemma chi_le_one (y : ℝ) : chi y ≤ 1 := by rw [chi]; exact (averagedCutoff_bounds _ _).2
lemma chi_antitone : Antitone chi := by rw [chi]; exact averagedCutoff_antitone _
lemma chi_eq_one {y : ℝ} (hy : y ≤ 0) : chi y = 1 := by rw [chi]; exact averagedCutoff_eq_one hy
lemma chi_eq_zero {y : ℝ} (hy : 1 ≤ y) : chi y = 0 := by rw [chi]; exact averagedCutoff_eq_zero hy
lemma chi_contDiff {n : ℕ∞} : ContDiff ℝ n chi := by
  rw [chi]
  exact (averagedCutoff_contDiff _).of_le (by simp)

theorem chi_derivative_bound (j : ℕ) (hj : j ≤ kernelDerivativeOrder + 1) (x : ℝ) :
    |iteratedDeriv j chi x| ≤ (4 * (kernelDerivativeOrder : ℝ) + 4) ^ j := by
  rw [chi]
  exact averagedCutoff_derivative_bound _ j hj x

def xi : ℕ → ℝ → ℝ
  | 0, y => chi y
  | j + 1, y => chi (y - (j + 1)) - chi (y - j)

lemma xi_nonneg (j : ℕ) (y : ℝ) : 0 ≤ xi j y := by
  cases j with
  | zero => exact chi_nonneg _
  | succ j =>
    apply sub_nonneg.mpr
    apply chi_antitone
    linarith

lemma xi_contDiff (j : ℕ) {n : ℕ∞} : ContDiff ℝ n (xi j) := by
  cases j with
  | zero => exact chi_contDiff
  | succ j =>
    have hleft : ContDiff ℝ n (fun y : ℝ ↦ chi (y - ((j : ℝ) + 1))) :=
      chi_contDiff.comp (show ContDiff ℝ n (fun y : ℝ ↦ y - ((j : ℝ) + 1)) by fun_prop)
    have hright : ContDiff ℝ n (fun y : ℝ ↦ chi (y - j)) :=
      chi_contDiff.comp (show ContDiff ℝ n (fun y : ℝ ↦ y - j) by fun_prop)
    exact hleft.sub hright

theorem sum_xi_range (k : ℕ) (y : ℝ) :
    (∑ j ∈ Finset.range (k + 1), xi j y) = chi (y - k) := by
  induction k with
  | zero => simp [xi]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [xi, Nat.cast_add, Nat.cast_one]
    ring

theorem sum_xi_fin {k : ℕ} (hk : 0 < k) (y : ℝ) :
    (∑ j : Fin k, xi j y) = chi (y - (k - 1 : ℕ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ xi j y)]
  have h := sum_xi_range (k - 1) y
  simpa only [Nat.sub_add_cancel hk] using h

lemma xi_eq_zero_of_upper (j : ℕ) {y : ℝ} (hy : (j : ℝ) + 1 ≤ y) : xi j y = 0 := by
  cases j with
  | zero => exact chi_eq_zero (by simpa using hy)
  | succ j =>
    rw [xi, chi_eq_zero (by push_cast at hy; linarith),
      chi_eq_zero (by push_cast at hy; linarith)]
    ring

def gridWeight {ι : Type*} [Fintype ι] {k : ℕ} (j : ι → Fin k) (y : ι → ℝ) : ℝ :=
  ∏ i, xi (j i) (y i)

def gridCutoff {ι : Type*} [Fintype ι] (k : ℕ) (h δ : ℝ) (y : ι → ℝ) : ℝ :=
  ∑ j : ι → Fin k,
    if h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ δ then gridWeight j y else 0

theorem sum_gridWeight {ι : Type*} [Fintype ι] {k : ℕ} (hk : 0 < k) (y : ι → ℝ) :
    (∑ j : ι → Fin k, gridWeight j y) = ∏ i, chi (y i - (k - 1 : ℕ)) := by
  unfold gridWeight
  rw [← Fintype.prod_sum (fun i (j : Fin k) ↦ xi j (y i))]
  simp_rw [sum_xi_fin hk]

def smoothGridKernel {ι : Type*} [Fintype ι] (k : ℕ) (h δ : ℝ) (y : ι → ℝ) : ℝ :=
  gridCutoff k h δ y * rectangleTensor 1 y

theorem gridCutoff_contDiff {ι : Type*} [Fintype ι] (k : ℕ) (h δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (gridCutoff (ι := ι) k h δ) := by
  unfold gridCutoff
  apply ContDiff.sum
  intro j _
  split_ifs
  · apply contDiff_prod
    intro i _
    exact (xi_contDiff (j i)).comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)
  · exact contDiff_const

end

end Erdos287.KernelIntegrals
end

-- Source: Erdos287/KernelIntegrals/DerivativeBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Erdos287.KernelIntegrals.kernelDerivativeOrder Erdos287.KernelIntegrals.chi
namespace Erdos287.KernelIntegrals

noncomputable section

open Set

theorem xi_derivative_bound (i j : ℕ) (hj : j ≤ kernelDerivativeOrder + 1) (x : ℝ) :
    |iteratedDeriv j (xi i) x| ≤ 2 * (4 * (kernelDerivativeOrder : ℝ) + 4) ^ j := by
  cases i with
  | zero =>
    have hp : 0 ≤ (4 * (kernelDerivativeOrder : ℝ) + 4) ^ j := by positivity
    exact (chi_derivative_bound j hj x).trans (by linarith)
  | succ i =>
    have hf : ContDiffAt ℝ j (fun y : ℝ ↦ chi (y - ((i : ℝ) + 1))) x :=
      (chi_contDiff.comp (show ContDiff ℝ (j : ℕ∞) (fun y : ℝ ↦ y - ((i : ℝ) + 1)) by fun_prop)).contDiffAt
    have hg : ContDiffAt ℝ j (fun y : ℝ ↦ chi (y - i)) x :=
      (chi_contDiff.comp (show ContDiff ℝ (j : ℕ∞) (fun y : ℝ ↦ y - i) by fun_prop)).contDiffAt
    change |iteratedDeriv j (fun y : ℝ ↦ chi (y - ((i : ℝ) + 1)) - chi (y - i)) x| ≤ _
    rw [iteratedDeriv_fun_sub hf hg, iteratedDeriv_comp_sub_const, iteratedDeriv_comp_sub_const]
    calc
      _ ≤ |iteratedDeriv j chi (x - ((i : ℝ) + 1))| + |iteratedDeriv j chi (x - i)| := abs_sub _ _
      _ ≤ _ := by linarith [chi_derivative_bound j hj (x - ((i : ℝ) + 1)), chi_derivative_bound j hj (x - i)]

theorem g_iteratedDeriv (j : ℕ) (y : ℝ) :
    iteratedDeriv j g y = (-1 : ℝ) ^ j * (j.factorial : ℝ) * (1 + y) ^ (-1 - (j : ℤ)) := by
  have h := iteratedDerivWithin_one_div (𝕜 := ℝ) j isOpen_univ (mem_univ (1 + y))
  rw [iteratedDerivWithin_univ] at h
  have heq : g = fun y : ℝ ↦ (fun x : ℝ ↦ 1 / x) (1 + y) := rfl
  rw [heq, iteratedDeriv_comp_const_add]
  exact h

theorem g_derivative_bound (j : ℕ) {y : ℝ} (hy : -(1 / 2 : ℝ) ≤ y) :
    |iteratedDeriv j g y| ≤ 2 ^ (j + 1) * (j.factorial : ℝ) := by
  rw [g_iteratedDeriv]
  have hp : 0 < 1 + y := by linarith
  have hfactor : (0 : ℝ) ≤ j.factorial := by positivity
  have hz : (-1 - (j : ℤ)) = -((j + 1 : ℕ) : ℤ) := by omega
  rw [hz, zpow_neg, zpow_natCast]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hfactor,
    abs_inv, abs_of_pos (pow_pos hp _)]
  have hi : (1 + y)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hp).mpr
    linarith
  have hb := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hi (j + 1)
  rw [inv_pow] at hb
  nlinarith [mul_le_mul_of_nonneg_left hb hfactor]

theorem gridFactor_derivative_bound (i j : ℕ) (hj : j ≤ kernelDerivativeOrder + 1)
    {y : ℝ} (hy : -(1 / 2 : ℝ) ≤ y) :
    |iteratedDeriv j (fun x ↦ xi i x * g x) y| ≤
      2 ^ (2 * j + 2) * (j.factorial : ℝ) * (4 * (kernelDerivativeOrder : ℝ) + 4) ^ j := by
  let B : ℝ := 4 * (kernelDerivativeOrder : ℝ) + 4
  have hB : 1 ≤ B := by
    have hr : 0 ≤ (kernelDerivativeOrder : ℝ) := by positivity
    unfold B
    linarith
  have hxi : ContDiffAt ℝ j (xi i) y := (xi_contDiff i (n := j)).contDiffAt
  have hg : ContDiffAt ℝ j g y := by
    unfold g
    apply contDiffAt_const.div (contDiffAt_const.add contDiffAt_id)
    have hp : 0 < 1 + y := by linarith
    exact ne_of_gt hp
  have hterm : ∀ l ∈ Finset.range (j + 1),
      |(j.choose l : ℝ) * iteratedDeriv l (xi i) y * iteratedDeriv (j - l) g y| ≤
        (j.choose l : ℝ) * ((2 * B ^ j) * (2 ^ (j + 1) * (j.factorial : ℝ))) := by
    intro l hl
    have hlj : l ≤ j := by have := Finset.mem_range.mp hl; omega
    have hxl : |iteratedDeriv l (xi i) y| ≤ 2 * B ^ j :=
      (xi_derivative_bound i l (by omega) y).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hlj) (by norm_num))
    have hgl : |iteratedDeriv (j - l) g y| ≤ 2 ^ (j + 1) * (j.factorial : ℝ) := by
      apply (g_derivative_bound (j - l) hy).trans
      apply mul_le_mul
      · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      · exact_mod_cast Nat.factorial_le (show j - l ≤ j by omega)
      · positivity
      · positivity
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ = (j.choose l : ℝ) * (|iteratedDeriv l (xi i) y| * |iteratedDeriv (j - l) g y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hxl hgl (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _)
  change |iteratedDeriv j (xi i * g) y| ≤ _
  rw [iteratedDeriv_mul hxi hg]
  calc
    _ ≤ ∑ l ∈ Finset.range (j + 1),
        |(j.choose l : ℝ) * iteratedDeriv l (xi i) y * iteratedDeriv (j - l) g y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range (j + 1),
        (j.choose l : ℝ) * ((2 * B ^ j) * (2 ^ (j + 1) * (j.factorial : ℝ))) :=
      Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ j * ((2 * B ^ j) * (2 ^ (j + 1) * (j.factorial : ℝ))) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose j
    _ = _ := by
      change _ = 2 ^ (2 * j + 2) * (j.factorial : ℝ) * B ^ j
      rw [show 2 * j + 2 = j + (j + 1) + 1 by omega, pow_succ, pow_add]
      ring

end

end Erdos287.KernelIntegrals
end

-- Source: Erdos287/KernelIntegrals/SmoothMoments.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory Set

theorem boxMeasure_eq_restrict {ι : Type*} [Fintype ι] (k h : ℝ) :
    boxMeasure ι k h = volume.restrict (Set.univ.pi fun _ : ι ↦ Ioc 0 (h * (k - 1))) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

end

end Erdos287.KernelIntegrals
end

-- Source: Erdos287/KernelIntegrals/Marginals.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory Set

instance boxMeasure_sigmaFinite (ι : Type*) [Fintype ι] (k h : ℝ) :
    SigmaFinite (boxMeasure ι k h) := by
  unfold boxMeasure
  infer_instance

end

end Erdos287.KernelIntegrals
end

-- Source: Erdos287/Arithmetic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

def B (K : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 K, Nat.lcmUpto K / j

end Erdos287
end

-- Source: Erdos287/Problem.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
The definition of max_gap and the problem statement are adapted from
FormalConjectures/ErdosProblems/287.lean at d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af.
-/
section
namespace Erdos287

end Erdos287
end

-- Source: Erdos287/Reduction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

end Erdos287
end

-- Source: Erdos287/Intervals.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

end Erdos287
end

-- Source: Erdos287/Template.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

structure IntegerTemplate (k : ℕ) where
  point : Fin k → ℕ
  positive : ∀ i, 0 < point i
  increasing : StrictMono point
  difference_dvd : ∀ i j, i < j → point j - point i ∣ point i

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

def modulus : ℕ := Finset.univ.lcm A.point

theorem point_dvd_modulus (i : Fin k) : A.point i ∣ A.modulus :=
  Finset.dvd_lcm (Finset.mem_univ i)

def edgeDifference (i j : Fin k) : ℕ := A.point j - A.point i

end IntegerTemplate

end Erdos287
end

-- Source: Erdos287/Certificates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

end Erdos287
end

-- Source: Erdos287/Geometry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

end IntegerTemplate

end Erdos287
end

-- Source: Erdos287/Grouped.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

end IntegerTemplate

end Erdos287
end

-- Source: Erdos287/PrimeMoments.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

end IntegerTemplate

end Erdos287
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/ArithmeticFunction/LYTransform/Basic.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

open Nat Finset Finsupp
open ArithmeticFunction Moebius

variable {R W k : ℕ} {m : Fin k} {l y : (Fin k → ℕ) →₀ ℝ} {d r : Fin k → ℕ} {c : ℝ}

namespace PrimeGaps

noncomputable def lToY {k : ℕ} : ((Fin k → ℕ) →₀ ℝ) →ₗ[ℝ] (Fin k → ℕ) →₀ ℝ where
  toFun l := Finsupp.onFinset (Fintype.piFinset fun i ↦ range (l.support.sup (· i) + 1))
    (fun r ↦ (∏ i, μ (r i) * φ (r i)) * l.sum fun d ld ↦
      if ∀ i, r i ∣ d i ∧ Squarefree (d i) then ld / ∏ i, d i else 0) fun r hr ↦ by
      simp_rw [Fintype.mem_piFinset, mem_range_succ_iff]
      rw [mul_ne_zero_iff] at hr
      obtain ⟨d, hld, hd⟩ := exists_ne_zero_of_sum_ne_zero hr.2
      simp only [ne_eq, ite_eq_right_iff, div_eq_zero_iff, Finset.prod_eq_zero_iff,
        cast_eq_zero, Classical.not_imp] at hd
      exact fun i ↦ (le_of_dvd (by grind) (hd.1 i).1).trans <| le_sup (f := (· i)) hld
  map_add' l₁ l₂ := ext fun r ↦ by
    simp_rw [Finsupp.add_apply, Finsupp.onFinset_apply]
    rw [sum_add_index (by simp) (by simp [add_div, ite_add_zero]), mul_add]
  map_smul' c l := ext fun r ↦ by
    simp_rw [Finsupp.smul_apply, Finsupp.onFinset_apply]
    rw [sum_smul_index (by simp), RingHom.id_apply, smul_eq_mul]
    simp_rw [mul_div_assoc, ← mul_ite_zero, ← Finsupp.mul_sum]
    ac_rfl

noncomputable def yToL {k : ℕ} : ((Fin k → ℕ) →₀ ℝ) →ₗ[ℝ] (Fin k → ℕ) →₀ ℝ where
  toFun y := Finsupp.onFinset (Fintype.piFinset fun i ↦ range (y.support.sup (· i) + 1))
    (fun d ↦ (∏ i, μ (d i) * d i) * y.sum fun r yr ↦
      if ∀ i, d i ∣ r i ∧ Squarefree (r i) then yr / ∏ i, φ (r i) else 0) fun d hd ↦ by
      simp_rw [Fintype.mem_piFinset, mem_range_succ_iff]
      rw [mul_ne_zero_iff] at hd
      obtain ⟨r, hyr, hr⟩ := exists_ne_zero_of_sum_ne_zero hd.2
      simp only [ne_eq, ite_eq_right_iff, div_eq_zero_iff, Finset.prod_eq_zero_iff,
        cast_eq_zero, Classical.not_imp, Nat.totient_eq_zero] at hr
      exact fun i ↦ (le_of_dvd (by grind) (hr.1 i).1).trans <| le_sup (f := (· i)) hyr
  map_add' l₁ l₂ := ext fun r ↦ by
    simp_rw [Finsupp.add_apply, Finsupp.onFinset_apply]
    rw [sum_add_index (by simp) (by simp [add_div, ite_add_zero]), mul_add]
  map_smul' c l := ext fun r ↦ by
    simp_rw [Finsupp.smul_apply, Finsupp.onFinset_apply]
    rw [sum_smul_index (by simp), RingHom.id_apply, smul_eq_mul]
    simp_rw [mul_div_assoc, ← mul_ite_zero, ← Finsupp.mul_sum]
    ac_rfl

theorem lToY_apply' : lToY l r = (∏ i, μ (r i) * φ (r i)) * l.sum fun d ld ↦
    if ∀ i, r i ∣ d i ∧ Squarefree (d i) then ld / ∏ i, d i else 0 := rfl

theorem lToY_apply (hl : l.HasPermissibleSupport R W) :
    lToY l r = (∏ i, μ (r i) * φ (r i)) * l.sum fun d ld ↦
      if ∀ i, r i ∣ d i then ld / ∏ i, d i else 0 := by
  rw [lToY_apply']
  congr 1
  exact sum_congr rfl fun d hd ↦ by simp [hl.squarefree_of_ne_zero (mem_support_iff.mp hd)]

end PrimeGaps

open PrimeGaps in
theorem Finsupp.HasPermissibleSupport.lToY (hl : l.HasPermissibleSupport R W) :
    (lToY l).HasPermissibleSupport R W := fun r hyr ↦ by
  simp_rw [mem_support_iff, lToY_apply hl, mul_ne_zero_iff] at hyr
  obtain ⟨d, hld, hd⟩ := exists_ne_zero_of_sum_ne_zero hyr.2
  simp_rw [ite_ne_right_iff, div_ne_zero_iff] at hd
  exact mem_permissibleSupport_of_dvd (hl hld) hd.1

namespace PrimeGaps

theorem yToL_apply' : yToL y d = (∏ i, μ (d i) * d i) * y.sum fun r yr ↦
    if ∀ i, d i ∣ r i ∧ Squarefree (r i) then yr / ∏ i, φ (r i) else 0 := rfl

theorem yToL_apply (hy : y.HasPermissibleSupport R W) :
    yToL y d = (∏ i, μ (d i) * d i) * y.sum fun r yr ↦
      if ∀ i, d i ∣ r i then yr / ∏ i, φ (r i) else 0 := by
  rw [yToL_apply']
  congr 1
  exact sum_congr rfl fun r hr ↦ by simp [hy.squarefree_of_ne_zero (mem_support_iff.mp hr)]

end PrimeGaps

open PrimeGaps in
theorem Finsupp.HasPermissibleSupport.yToL (hy : y.HasPermissibleSupport R W) :
    (yToL y).HasPermissibleSupport R W := fun d hd ↦ by
  simp_rw [mem_support_iff, yToL_apply hy, mul_ne_zero_iff] at hd
  obtain ⟨r, hyr, hr⟩ := exists_ne_zero_of_sum_ne_zero hd.2
  simp_rw [ite_ne_right_iff, div_ne_zero_iff] at hr
  exact mem_permissibleSupport_of_dvd (hy hyr) hr.1

namespace PrimeGaps

end PrimeGaps
end
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/Sieve/Common/Expansion.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace PrimeGaps.Expansion

end PrimeGaps.Expansion

end
end

-- Source: Erdos287/SieveWeights/Weights.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.PrimeGapsLib.
Authors: Axiom Math

Modified for Erdős 287: affine forms, arbitrary finite windows and test functions;
interfaces for the project's zero-, single- and pair-prime moments.
-/
section
open scoped BigOperators Finset

namespace Erdos287.MaynardSieve

variable {k : ℕ}

def affineForm (a : Fin k → ℕ) (i : Fin k) (n : ℕ) : ℕ := a i * n + 1

noncomputable def divisorSum (a : Fin k → ℕ) (lam : (Fin k → ℕ) →₀ ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ lam.support with (∀ i, d i ∣ affineForm a i n), lam d

noncomputable def squareWeight (a : Fin k → ℕ) (lam : (Fin k → ℕ) →₀ ℝ) (n : ℕ) : ℝ :=
  (divisorSum a lam n) ^ 2

theorem squareWeight_nonneg (a : Fin k → ℕ) (lam : (Fin k → ℕ) →₀ ℝ) (n : ℕ) :
    0 ≤ squareWeight a lam n := sq_nonneg _

end Erdos287.MaynardSieve

namespace Erdos287.IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

def primeSlopes : Fin k → ℕ := fun i => A.modulus / A.point i

end Erdos287.IntegerTemplate
end

-- Source: Erdos287/CommonScale.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

seal sieveDimension M26

end Erdos287
end

-- Source: Erdos287/CRT.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

end Erdos287
end

-- Source: Erdos287/TemplateBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

def height : ℕ := Finset.univ.sup A.point

end IntegerTemplate

end Erdos287
end

-- Source: Erdos287/PreSieve.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

def preSievePrimes (U D : ℕ) : Finset ℕ := Nat.primesLE U ∪ D.primeFactors

def preSieveModulus (U D : ℕ) : ℕ := ∏ p ∈ preSievePrimes U D, p

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

end IntegerTemplate

end Erdos287
end

-- Source: Erdos287/SieveWeights/FiniteCRT.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.PrimeGapsLib.
Authors: Axiom Math

Modified for Erdős 287: extracted the complete finite CRT declarations from
PrimeGapsTheory/Sieve/CRT.lean; explicit mathlib imports.
-/
section
open Finset

namespace Int

end Int
end

-- Source: Erdos287/SieveWeights/AffineCRT.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.PrimeGapsLib.
Authors: Axiom Math

Modified for Erdős 287: arbitrary affine slopes and interval endpoints; the
rounding bound adapts PrimeGapsTheory/Sieve/S1/CRT.lean's finite count proof.
-/
section
open scoped BigOperators Finset

namespace Erdos287.MaynardSieve

def CoprimeModuli {k : ℕ} (W : ℕ) (q : Fin k → ℕ) : Prop :=
  Pairwise (Function.onFun Nat.Coprime (Fin.cons W q : Fin (k + 1) → ℕ))

end Erdos287.MaynardSieve
end

-- Source: Erdos287/PreSieve/CRT.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.IntegerTemplate

open MaynardSieve

variable {k : ℕ} (A : IntegerTemplate k)

noncomputable def divisorPairDensity (U : ℕ) (d e : Fin k → ℕ) : ℝ := by
  classical
  let q := fun i => Nat.lcm (d i) (e i)
  exact if CoprimeModuli (preSieveModulus U A.modulus) q ∧
      ∀ i, (A.primeSlopes i).Coprime (q i)
    then 1 / (preSieveModulus U A.modulus * ∏ i, q i : ℕ) else 0

end Erdos287.IntegerTemplate
end

-- Source: Erdos287/EulerFactors/RestrictedProduct.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.EulerFactors

noncomputable section

open Filter Topology

end

end Erdos287.EulerFactors
end

-- Source: Erdos287/HolomorphicPoincare/NativeCuspDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare HolomorphicSieve Filter
open scoped MatrixGroups ModularForm Topology

def nAtivePrincipalTranslatedForm {N k : ℕ} (f : Forms N k) (a : SL(2, ℤ)) :
    SlashInvariantForm (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)) (k : ℤ) where
  toFun := (f : UpperHalfPlane → ℂ) ∣[(k : ℤ)] a
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    have hconj := (CongruenceSubgroup.Gamma_normal N).conj_mem g hg a
    have hlevel : a * g * a⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
      (CongruenceSubgroup.Gamma_mem.mp hconj).2.2.1
    have he : a * g = (a * g * a⁻¹) * a := by group
    change ((f : UpperHalfPlane → ℂ) ∣[(k : ℤ)] a) ∣[(k : ℤ)] g = _
    rw [← SlashAction.slash_mul, he, SlashAction.slash_mul]
    exact congrArg (fun F => F ∣[(k : ℤ)] a)
      (SlashInvariantForm.slash_action_eqn f _ ⟨a * g * a⁻¹, hlevel, rfl⟩)

lemma nAtive_slash_exp_decay {N k : ℕ} [NeZero N] (f : Forms N k) (a : SL(2, ℤ)) :
    ((f : UpperHalfPlane → ℂ) ∣[(k : ℤ)] a) =O[atImInfty]
      (fun z => Real.exp (-2 * Real.pi * z.im / N)) := by
  have hz := CuspFormClass.zero_at_infty_slash f a
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex (nAtivePrincipalTranslatedForm f a)
    (show (N : ℝ) ∈ (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods by
      simp only [CongruenceSubgroup.strictPeriods_Gamma]
      exact AddSubgroup.mem_zmultiples _)
  exact hz.exp_decay_atImInfty (by exact_mod_cast NeZero.pos N) hp
    ((ModularFormClass.holo f).slash _ _) hz.isBoundedAtImInfty

theorem nAtive_slash_polynomial_decay {N k : ℕ} [NeZero N] (f : Forms N k)
    (a : SL(2, ℤ)) (r : ℝ) :
    Tendsto (fun z : UpperHalfPlane => z.im ^ r * ‖((f : UpperHalfPlane → ℂ) ∣[(k : ℤ)] a) z‖)
      atImInfty (𝓝 0) := by
  have hnR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r (2 * Real.pi / N)
    (by positivity)).comp (show Tendsto (fun z : UpperHalfPlane => z.im) atImInfty atTop from tendsto_comap)
  obtain ⟨C, hC, hb⟩ := (nAtive_slash_exp_decay f a).norm_left.exists_pos
  apply squeeze_zero' (Filter.Eventually.of_forall (fun z => mul_nonneg (Real.rpow_nonneg z.im_pos.le _) (norm_nonneg _))) _
    (by simpa only [mul_zero] using ht.const_mul C)
  filter_upwards [hb.bound] with z hz
  have hh := mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg z.im_pos.le r)
  have he : -2 * Real.pi * z.im / N = -(2 * Real.pi / N) * z.im := by ring
  simpa only [Real.norm_eq_abs, abs_norm, abs_of_pos (Real.exp_pos _), mul_left_comm,
    Function.comp_apply, he] using hh

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/CuspNormalizer/MixedCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.CuspNormalizer.Data

open scoped MatrixGroups

variable {u v : ℕ}

def relativeMatrix (w r : Data u v) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(u : ℤ) * w.d * r.a - (v : ℤ) * w.c * r.b,
      -w.b * r.a + w.a * r.b;
      (u : ℤ) * v * (w.d * r.c - w.c * r.d),
      (u : ℤ) * w.a * r.d - (v : ℤ) * w.b * r.c]

lemma det_relativeMatrix (w r : Data u v) : (relativeMatrix w r).det = 1 := by
  calc
    _ = ((u : ℤ) * w.a * w.d - (v : ℤ) * w.b * w.c) *
        ((u : ℤ) * r.a * r.d - (v : ℤ) * r.b * r.c) := by
      simp only [relativeMatrix, Matrix.det_fin_two_of]
      ring
    _ = 1 := by rw [w.bezout, r.bezout]; norm_num

def relativeElement (w r : Data u v) : SL(2, ℤ) :=
  ⟨relativeMatrix w r, det_relativeMatrix w r⟩

lemma relativeElement_mem_Gamma0 (w r : Data u v) :
    relativeElement w r ∈ CongruenceSubgroup.Gamma0 (u * v) := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨w.d * r.c - w.c * r.d, ?_⟩
  simp [relativeElement, relativeMatrix, Nat.cast_mul]

lemma relativeMatrix_mul (w r : Data u v) :
    relativeMatrix w r * w.integralMatrix = r.integralMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativeMatrix, integralMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (u : ℤ) * r.a * w.bezout
  · linear_combination r.b * w.bezout
  · linear_combination (u : ℤ) * v * r.c * w.bezout
  · linear_combination (u : ℤ) * r.d * w.bezout

lemma realEmbedding_relativeElement_mul (w r : Data u v) (hu : 0 < u) :
    realEmbedding (relativeElement w r) * w.element hu = r.element hu := by
  apply Subtype.ext
  change (relativeMatrix w r).map (Int.castRingHom ℝ) * w.matrix = r.matrix
  rw [matrix, matrix, Matrix.mul_smul]
  congr 1
  simpa only [map_mul, RingHom.mapMatrix_apply] using
    congrArg ((Int.castRingHom ℝ).mapMatrix) (relativeMatrix_mul w r)

def leftMultiply (w : Data u v) (x y k t : ℤ)
    (hdet : x * t - y * ((u : ℤ) * v * k) = 1) : Data u v where
  a := x * w.a + (v : ℤ) * y * w.c
  b := x * w.b + (u : ℤ) * y * w.d
  c := (u : ℤ) * k * w.a + t * w.c
  d := (v : ℤ) * k * w.b + t * w.d
  bezout := by
    calc
      _ = (x * t - y * ((u : ℤ) * v * k)) *
          ((u : ℤ) * w.a * w.d - (v : ℤ) * w.b * w.c) := by ring
      _ = 1 := by rw [hdet, w.bezout]; norm_num

lemma integralMatrix_leftMultiply (w : Data u v) (x y k t : ℤ)
    (hdet : x * t - y * ((u : ℤ) * v * k) = 1) :
    (w.leftMultiply x y k t hdet).integralMatrix =
      !![x, y; (u : ℤ) * v * k, t] * w.integralMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [integralMatrix, leftMultiply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma exists_mixedCoordinates (w : Data u v) (hu : 0 < u) (g : SL(2, ℤ))
    (hg : g ∈ CongruenceSubgroup.Gamma0 (u * v)) :
    ∃ r : Data u v, realEmbedding g * w.element hu = r.element hu := by
  have hdiv : ((u * v : ℕ) : ℤ) ∣ g 1 0 := by
    simpa only [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] using hg
  obtain ⟨k, hk⟩ := hdiv
  have hk' : g 1 0 = (u : ℤ) * v * k := by simpa only [Nat.cast_mul] using hk
  have hdet : g 0 0 * g 1 1 - g 0 1 * ((u : ℤ) * v * k) = 1 := by
    simpa only [Matrix.det_fin_two, hk'] using g.property
  refine ⟨w.leftMultiply (g 0 0) (g 0 1) k (g 1 1) hdet, ?_⟩
  apply Subtype.ext
  change g.val.map (Int.castRingHom ℝ) * w.matrix =
    (w.leftMultiply (g 0 0) (g 0 1) k (g 1 1) hdet).matrix
  rw [matrix, matrix, Matrix.mul_smul, integralMatrix_leftMultiply]
  congr 1
  rw [Matrix.map_mul]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hk']

end Erdos287.CuspNormalizer.Data
end
end

-- Source: Erdos287/CuspNormalizer/MixedRows.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.CuspNormalizer

open scoped MatrixGroups

def MixedRow (u v : ℕ) := {p : ℤ × ℤ // IsCoprime ((u : ℤ) * p.2) ((v : ℤ) * p.1)}

namespace Data

variable {u v : ℕ}

lemma mixedRow_isCoprime (r : Data u v) : IsCoprime ((u : ℤ) * r.d) ((v : ℤ) * r.c) := by
  refine ⟨r.a, -r.b, ?_⟩
  linear_combination r.bezout

lemma c_ne_zero_of_one_lt_u (r : Data u v) (hu : 1 < u) : r.c ≠ 0 := by
  intro hc
  have hdiv : (u : ℤ) ∣ 1 := ⟨r.a * r.d, by simpa only [hc, mul_zero, sub_zero, mul_assoc] using r.bezout.symm⟩
  have hdivN : u ∣ 1 := by exact_mod_cast hdiv
  have he := Nat.eq_one_of_dvd_one hdivN
  omega

def rightShift (r : Data u v) (k : ℤ) : Data u v where
  a := r.a
  b := r.b + (u : ℤ) * r.a * k
  c := r.c
  d := r.d + (v : ℤ) * r.c * k
  bezout := by linear_combination r.bezout

end Data

namespace MixedRow

variable {u v : ℕ}

noncomputable def datum (r : MixedRow u v) : Data u v :=
  let a := Classical.choose r.property
  let b := Classical.choose (Classical.choose_spec r.property)
  { a := a, b := -b, c := r.val.1, d := r.val.2,
    bezout := by
      have h := Classical.choose_spec (Classical.choose_spec r.property)
      dsimp only [a, b]
      linear_combination h }

end MixedRow

end Erdos287.CuspNormalizer
end
end

-- Source: Erdos287/MaassPoincare/MixedCuspPhase.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer

def mixedRowOfUnit (u v c : ℕ) [NeZero (v * c)]
    (hcop : IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ)) (d : (ZMod (v * c))ˣ) : MixedRow u v :=
  ⟨((c : ℤ), (((d : ZMod (v * c)).val : ℕ) : ℤ)), by
    have hd : IsCoprime ((((d : ZMod (v * c)).val : ℕ) : ℤ)) ((v * c : ℕ) : ℤ) := by
      apply (ZMod.coe_int_isUnit_iff_isCoprime _ (v * c)).mp _ |>.symm
      simp
    simpa only [Nat.cast_mul] using hcop.mul_left hd⟩

lemma mixedRowOfUnit_top_inverse (u v c : ℕ) [NeZero (v * c)]
    (hcop : IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ)) (d : (ZMod (v * c))ˣ) :
    ((mixedRowOfUnit u v c hcop d).datum.a : ZMod (v * c)) =
      (↑(ZMod.unitOfIsCoprime (u : ℤ) hcop)⁻¹ : ZMod (v * c)) * (↑d⁻¹ : ZMod (v * c)) := by
  let r := (mixedRowOfUnit u v c hcop d).datum
  let e := ZMod.unitOfIsCoprime (u : ℤ) hcop
  have hu : (↑e⁻¹ : ZMod (v * c)) * (u : ZMod (v * c)) = 1 := by
    have he : (e : ZMod (v * c)) = (u : ZMod (v * c)) := by simp [e]
    simpa only [Units.inv_eq_val_inv, he] using e.inv_val
  have hd : (d : ZMod (v * c)) * (↑d⁻¹ : ZMod (v * c)) = 1 := d.val_inv
  have hdet : (u : ZMod (v * c)) * (r.a : ZMod (v * c)) * (d : ZMod (v * c)) = 1 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod (v * c))) r.bezout
    have hvc : (v : ZMod (v * c)) * (c : ZMod (v * c)) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_self]
    have hc : r.c = (c : ℤ) := rfl
    have hrd : (r.d : ZMod (v * c)) = (d : ZMod (v * c)) := by
      change ((((d : ZMod (v * c)).val : ℕ) : ℤ) : ZMod (v * c)) = _
      simp
    push_cast at hh
    rw [hc, hrd] at hh
    push_cast at hh
    have hz : (v : ZMod (v * c)) * (r.b : ZMod (v * c)) * (c : ZMod (v * c)) = 0 := by
      calc
        _ = ((v : ZMod (v * c)) * (c : ZMod (v * c))) * (r.b : ZMod (v * c)) := by ring
        _ = 0 := by rw [hvc, zero_mul]
    simpa only [hz, sub_zero] using hh
  change (r.a : ZMod (v * c)) = _
  calc
    _ = ((↑e⁻¹ : ZMod (v * c)) * (u : ZMod (v * c))) *
        ((r.a : ZMod (v * c)) * ((d : ZMod (v * c)) * (↑d⁻¹ : ZMod (v * c)))) := by
      rw [hu, hd, one_mul, mul_one]
    _ = (↑e⁻¹ : ZMod (v * c)) * ((u : ZMod (v * c)) * (r.a : ZMod (v * c)) * (d : ZMod (v * c))) *
        (↑d⁻¹ : ZMod (v * c)) := by ring
    _ = _ := by rw [hdet, mul_one]

lemma mixedRowOfUnit_phase (u v c : ℕ) [NeZero (v * c)]
    (hcop : IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ)) (n m : ℤ) (d : (ZMod (v * c))ˣ) :
    phase n (((mixedRowOfUnit u v c hcop d).datum.a : ℝ) / (v * c : ℕ)) *
      phase m (((d : ZMod (v * c)).val : ℝ) / (v * c : ℕ)) =
      ZMod.stdAddChar ((m : ZMod (v * c)) * (d : ZMod (v * c)) +
        ((n : ZMod (v * c)) * (↑(ZMod.unitOfIsCoprime (u : ℤ) hcop)⁻¹ : ZMod (v * c))) *
          (↑d⁻¹ : ZMod (v * c))) := by
  have he := phase_fraction_mul_eq_stdAddChar (v * c) n m
    (mixedRowOfUnit u v c hcop d).datum.a (((d : ZMod (v * c)).val : ℕ) : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val, mixedRowOfUnit_top_inverse] at he
  rw [he]
  congr 1
  ring

theorem sum_mixedRowOfUnit_phase (u v c : ℕ) [NeZero (v * c)]
    (hcop : IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ)) (n m : ℤ) :
    (∑ d : (ZMod (v * c))ˣ,
      phase n (((mixedRowOfUnit u v c hcop d).datum.a : ℝ) / (v * c : ℕ)) *
        phase m (((d : ZMod (v * c)).val : ℝ) / (v * c : ℕ))) =
      kloostermanSum (v * c) m
        (n * ((((ZMod.unitOfIsCoprime (u : ℤ) hcop)⁻¹ : (ZMod (v * c))ˣ) : ZMod (v * c)).val : ℕ)) := by
  unfold kloostermanSum
  apply Finset.sum_congr rfl
  intro d hd
  rw [mixedRowOfUnit_phase]
  push_cast
  rw [ZMod.natCast_zmod_val]

end
end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/MixedCuspGeometry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer Matrix MeasureTheory
open scoped MatrixGroups

lemma real_specialLinear_factorization (g : SL(2, ℝ)) (hc : g 1 0 ≠ 0) :
    g = realTranslation (g 0 0 / g 1 0) * scaledInversion (g 1 0) hc *
      realTranslation (g 1 1 / g 1 0) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  apply Subtype.ext
  change g.val = ((!![1, g 0 0 / g 1 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
    !![0, -(g 1 0)⁻¹; g 1 0, 0]) * !![1, g 1 1 / g 1 0; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
  all_goals field_simp [hc]
  all_goals linear_combination -hdet

lemma mixed_element_bottomLeft {u v : ℕ} (r : Data u v) (hu : 0 < u) :
    r.element hu 1 0 = Real.sqrt (u : ℝ) * ((v : ℝ) * r.c) := by
  have hs : Real.sqrt (u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne'
  have hsq := Real.sq_sqrt (Nat.cast_nonneg u : (0 : ℝ) ≤ u)
  change (Real.sqrt (u : ℝ))⁻¹ * (((u : ℤ) * v * r.c : ℤ) : ℝ) = _
  push_cast
  field_simp [hs]
  linear_combination -((v : ℝ) * (r.c : ℝ)) * hsq

lemma mixed_element_ratios {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) :
    r.element hu 0 0 / r.element hu 1 0 = (r.a : ℝ) / ((v : ℝ) * r.c) ∧
      r.element hu 1 1 / r.element hu 1 0 = (r.d : ℝ) / ((v : ℝ) * r.c) := by
  have hs : Real.sqrt (u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne'
  have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  constructor
  · change ((Real.sqrt (u : ℝ))⁻¹ * (((u : ℤ) * r.a : ℤ) : ℝ)) /
      ((Real.sqrt (u : ℝ))⁻¹ * (((u : ℤ) * v * r.c : ℤ) : ℝ)) = _
    push_cast
    field_simp [hs, hu0, hq]
  · change ((Real.sqrt (u : ℝ))⁻¹ * (((u : ℤ) * r.d : ℤ) : ℝ)) /
      ((Real.sqrt (u : ℝ))⁻¹ * (((u : ℤ) * v * r.c : ℤ) : ℝ)) = _
    push_cast
    field_simp [hs, hu0, hq]

lemma mixed_element_factorization {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) :
    r.element hu = realTranslation ((r.a : ℝ) / ((v : ℝ) * r.c)) *
      scaledInversion (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
        (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) *
      realTranslation ((r.d : ℝ) / ((v : ℝ) * r.c)) := by
  have hc : r.element hu 1 0 ≠ 0 := by
    rw [mixed_element_bottomLeft]
    exact mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq
  have he := real_specialLinear_factorization (r.element hu) hc
  rw [(mixed_element_ratios r hu hq).1, (mixed_element_ratios r hu hq).2] at he
  simpa only [mixed_element_bottomLeft] using he

lemma mixed_seed_fourier_factorization {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) (n m : ℤ) (φ : ℝ → ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    seed n φ (r.element hu • horocyclePoint x y hy) * phase (-m) x =
      (phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) * phase m ((r.d : ℝ) / ((v : ℝ) * r.c))) *
        geometricFourierKernel n m φ (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
          (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) hy
            (x + (r.d : ℝ) / ((v : ℝ) * r.c)) := by
  rw [mixed_element_factorization r hu hq, mul_smul, mul_smul, realTranslation_smul,
    realTranslation_smul, seed_realTranslate, ← horocyclePoint_add]
  unfold geometricFourierKernel
  rw [phase_add]
  have hh := phase_neg_mul m ((r.d : ℝ) / ((v : ℝ) * r.c))
  linear_combination -(phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) *
    seed n φ (scaledInversion (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
      (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) •
        horocyclePoint (x + (r.d : ℝ) / ((v : ℝ) * r.c)) y hy) * phase (-m) x) * hh

lemma integral_mixed_seed_fourier {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) (n m : ℤ) (φ : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, seed n φ (r.element hu • horocyclePoint x y hy) * phase (-m) x) =
      (phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) * phase m ((r.d : ℝ) / ((v : ℝ) * r.c))) *
        ∫ t : ℝ, geometricFourierKernel n m φ (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
          (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) hy t := by
  simp_rw [mixed_seed_fourier_factorization r hu hq n m φ hy]
  rw [integral_const_mul, integral_add_right_eq_self]

end
end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/MixedCuspCosets.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer CuspMultiplicity
open scoped MatrixGroups

lemma positiveRepresentative_eq_iff_det_zero {p q : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) (hq : IsCoprime q.1 q.2) :
    positiveRepresentative p = positiveRepresentative q ↔ p.1 * q.2 - p.2 * q.1 = 0 := by
  constructor
  · intro he
    have hc := congrArg Prod.fst he
    have hd := congrArg Prod.snd he
    by_cases hp0 : PositiveRow p <;> by_cases hq0 : PositiveRow q <;>
      simp only [positiveRepresentative, hp0, hq0, ↓reduceIte] at hc hd <;>
      nlinarith [congrArg (fun t : ℤ => t * q.2) hc, congrArg (fun t : ℤ => t * q.1) hd]
  · intro he
    apply eq_of_primitive_det_eq_zero (coprime_positiveRepresentative hp) (coprime_positiveRepresentative hq)
      (positive_positiveRepresentative hp) (positive_positiveRepresentative hq)
    by_cases hp0 : PositiveRow p <;> by_cases hq0 : PositiveRow q <;>
      simp only [positiveRepresentative, hp0, hq0, ↓reduceIte] <;> nlinarith

lemma mixedRow_coprime {u v : ℕ} (r : Data u v) : IsCoprime r.c r.d :=
  r.mixedRow_isCoprime.of_mul_left_right.of_mul_right_right.symm

lemma relativeElement_cross {u v : ℕ} (w r s : Data u v) :
    Data.relativeElement w r 1 0 * Data.relativeElement w s 1 1 -
      Data.relativeElement w r 1 1 * Data.relativeElement w s 1 0 =
        (u : ℤ) * v * (r.c * s.d - r.d * s.c) := by
  simp only [Data.relativeElement, Data.relativeMatrix, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.head_cons, Matrix.head_fin_const]
  linear_combination (u : ℤ) * v * (r.c * s.d - r.d * s.c) * w.bezout

lemma relativeElement_cosetRow_iff {u v : ℕ} (w r s : Data u v) (hu : 0 < u) (hv : 0 < v) :
    cosetRow (Data.relativeElement w r) = cosetRow (Data.relativeElement w s) ↔
      positiveRepresentative (r.c, r.d) = positiveRepresentative (s.c, s.d) := by
  rw [cosetRow_eq_iff, relativeElement_cross, positiveRepresentative_eq_iff_det_zero (mixedRow_coprime r) (mixedRow_coprime s)]
  have hnonzero : (u : ℤ) * v ≠ 0 := mul_ne_zero (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne')
  exact mul_eq_zero.trans (or_iff_right hnonzero)

def MixedPositiveRow (u v : ℕ) :=
  {r : ℤ × ℤ // IsCoprime ((u : ℤ) * r.2) ((v : ℤ) * r.1) ∧ PositiveRow r}

namespace MixedPositiveRow

variable {u v : ℕ}

def datum (r : MixedPositiveRow u v) : Data u v := MixedRow.datum (⟨r.val, r.property.1⟩ : MixedRow u v)

lemma datum_row (r : MixedPositiveRow u v) : (r.datum.c, r.datum.d) = r.val := rfl

lemma datum_positiveRepresentative (r : MixedPositiveRow u v) :
    positiveRepresentative (r.datum.c, r.datum.d) = r.val := by
  rw [datum_row]
  simp only [positiveRepresentative, r.property.2, ↓reduceIte]

def coset (w : Data u v) (r : MixedPositiveRow u v) : CuspCoset (u * v) :=
  mkCoset ⟨Data.relativeElement w r.datum, Data.relativeElement_mem_Gamma0 w r.datum⟩

lemma coset_injective (w : Data u v) (hu : 0 < u) (hv : 0 < v) : Function.Injective (coset w) := by
  intro r s he
  have hr := congrArg (row (N := u * v)) he
  have hh : cosetRow (Data.relativeElement w r.datum) = cosetRow (Data.relativeElement w s.datum) := hr
  rw [relativeElement_cosetRow_iff w _ _ hu hv, datum_positiveRepresentative, datum_positiveRepresentative] at hh
  exact Subtype.ext hh

def ofData (r : Data u v) : MixedPositiveRow u v :=
  ⟨positiveRepresentative (r.c, r.d), by
    refine ⟨?_, positive_positiveRepresentative (mixedRow_coprime r)⟩
    dsimp only [positiveRepresentative]
    split_ifs
    · exact r.mixedRow_isCoprime
    · simpa only [mul_neg] using r.mixedRow_isCoprime.neg_neg⟩

lemma ofData_positiveRepresentative (r : Data u v) :
    positiveRepresentative ((ofData r).datum.c, (ofData r).datum.d) = positiveRepresentative (r.c, r.d) :=
  datum_positiveRepresentative (ofData r)

lemma ofData_coset (w r : Data u v) (hu : 0 < u) (hv : 0 < v) :
    coset w (ofData r) = mkCoset ⟨Data.relativeElement w r, Data.relativeElement_mem_Gamma0 w r⟩ := by
  apply Quotient.sound
  change cosetRow (Data.relativeElement w (ofData r).datum) = cosetRow (Data.relativeElement w r)
  rw [relativeElement_cosetRow_iff w _ _ hu hv]
  exact ofData_positiveRepresentative r

lemma realEmbedding_injective : Function.Injective CuspNormalizer.realEmbedding := by
  intro g h he
  apply Subtype.ext
  ext i j
  have hh := congrArg (fun A : SL(2, ℝ) => A i j) he
  change (g i j : ℝ) = (h i j : ℝ) at hh
  exact_mod_cast hh

lemma coset_surjective (w : Data u v) (hu : 0 < u) (hv : 0 < v) : Function.Surjective (coset w) := by
  intro q
  induction q using Quotient.inductionOn with | h γ =>
    obtain ⟨r, hr⟩ := w.exists_mixedCoordinates hu γ.val γ.property
    refine ⟨ofData r, ?_⟩
    rw [ofData_coset w r hu hv]
    have he : Data.relativeElement w r = γ.val := by
      apply realEmbedding_injective
      apply mul_right_cancel (b := w.element hu)
      exact (w.realEmbedding_relativeElement_mul r hu).trans hr.symm
    apply Quotient.sound
    change cosetRow (Data.relativeElement w r) = cosetRow γ.val
    rw [he]

def equiv (w : Data u v) (hu : 0 < u) (hv : 0 < v) : MixedPositiveRow u v ≃ CuspCoset (u * v) :=
  Equiv.ofBijective (coset w) ⟨coset_injective w hu hv, coset_surjective w hu hv⟩

lemma term_coset (w : Data u v) (hu : 0 < u) (n : ℤ) (φ : ℝ → ℂ)
    (r : MixedPositiveRow u v) (z : UpperHalfPlane) :
    term n φ (coset w r) (w.element hu • z) = seed n φ (r.datum.element hu • z) := by
  change seed n φ (Data.relativeElement w r.datum • (w.element hu • z)) = _
  rw [← CuspNormalizer.realEmbedding_smul, ← mul_smul, Data.realEmbedding_relativeElement_mul]

end MixedPositiveRow

end
end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/MixedRowDecomposition.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section


open CuspNormalizer CuspMultiplicity

def MixedModulus (u v : ℕ) :=
  {c : ℕ // 0 < v * c ∧ IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ)}

instance {u v : ℕ} (q : MixedModulus u v) : NeZero (v * q.val) := ⟨q.property.1.ne'⟩

abbrev MixedRowParameters (u v : ℕ) := Σ q : MixedModulus u v, (ZMod (v * q.val))ˣ × ℤ

abbrev MixedNondiagonalRow (u v : ℕ) := {r : MixedPositiveRow u v // 0 < r.val.1}

def mixedParameterRow {u v : ℕ} (p : MixedRowParameters u v) : MixedPositiveRow u v :=
  let r := ((mixedRowOfUnit u v p.1.val p.1.property.2 p.2.1).datum).rightShift p.2.2
  ⟨(r.c, r.d), r.mixedRow_isCoprime, Or.inl (by
    change 0 < (p.1.val : ℤ)
    have hh := p.1.property.1
    exact_mod_cast (pos_of_mul_pos_right hh (Nat.zero_le v)))⟩

lemma mixedParameterRow_first {u v : ℕ} (p : MixedRowParameters u v) :
    (mixedParameterRow p).val.1 = (p.1.val : ℤ) := rfl

lemma mixedParameterRow_second {u v : ℕ} (p : MixedRowParameters u v) :
    (mixedParameterRow p).val.2 = (((p.2.1 : ZMod (v * p.1.val)).val : ℕ) : ℤ) +
      ((v * p.1.val : ℕ) : ℤ) * p.2.2 := by
  change _ + (v : ℤ) * (p.1.val : ℤ) * p.2.2 = _
  rw [Nat.cast_mul]
  rfl

lemma mixedParameterRow_positive {u v : ℕ} (p : MixedRowParameters u v) :
    0 < (mixedParameterRow p).val.1 := by
  rw [mixedParameterRow_first]
  have hh := p.1.property.1
  exact_mod_cast (pos_of_mul_pos_right hh (Nat.zero_le v))

lemma mixedParameterRow_injective {u v : ℕ} : Function.Injective (mixedParameterRow (u := u) (v := v)) := by
  rintro ⟨q, d, k⟩ ⟨r, e, l⟩ he
  have hc := congrArg (fun t : MixedPositiveRow u v => t.val.1) he
  simp only [mixedParameterRow_first] at hc
  have hqr : q = r := by apply Subtype.ext; exact_mod_cast hc
  cases hqr
  have hd := congrArg (fun t : MixedPositiveRow u v => t.val.2) he
  simp only [mixedParameterRow_second] at hd
  have hres := congrArg (fun z : ℤ => (z : ZMod (v * q.val))) hd
  push_cast at hres
  have hzero : (v : ZMod (v * q.val)) * (q.val : ZMod (v * q.val)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  simp only [hzero, zero_mul, add_zero, ZMod.natCast_zmod_val] at hres
  have hde : d = e := Units.ext hres
  cases hde
  have hkl : k = l := mul_left_cancel₀ (by exact_mod_cast NeZero.ne (v * q.val)) (add_left_cancel hd)
  cases hkl
  rfl

lemma exists_mixed_parameters {u v : ℕ} (hv : 0 < v) (r : MixedNondiagonalRow u v) :
    ∃ p : MixedRowParameters u v, mixedParameterRow p = r.val := by
  let c := r.val.val.1.toNat
  have hc : (c : ℤ) = r.val.val.1 := Int.toNat_of_nonneg r.property.le
  have hcpos : 0 < c := by dsimp only [c]; omega
  have hcop : IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ) := by
    have hh := r.val.property.1.of_mul_left_left
    simpa only [Nat.cast_mul, hc] using hh
  letI : NeZero (v * c) := ⟨(Nat.mul_pos hv hcpos).ne'⟩
  let q : MixedModulus u v := ⟨c, Nat.mul_pos hv hcpos, hcop⟩
  have hdcop : IsCoprime r.val.val.2 ((v * c : ℕ) : ℤ) := by
    have hh := r.val.property.1.of_mul_left_right
    simpa only [Nat.cast_mul, hc] using hh
  let d := ZMod.unitOfIsCoprime r.val.val.2 hdcop
  refine ⟨⟨q, d, r.val.val.2 / ((v * c : ℕ) : ℤ)⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hc
  · rw [mixedParameterRow_second]
    change (((d : ZMod (v * c)).val : ℕ) : ℤ) +
      ((v * c : ℕ) : ℤ) * (r.val.val.2 / ((v * c : ℕ) : ℤ)) = r.val.val.2
    have hd : (d : ZMod (v * c)) = (r.val.val.2 : ZMod (v * c)) := rfl
    rw [hd, ZMod.val_intCast]
    exact Int.emod_add_mul_ediv _ _

def mixedRowDecompositionEquiv {u v : ℕ} (hv : 0 < v) :
    MixedRowParameters u v ≃ MixedNondiagonalRow u v :=
  Equiv.ofBijective (fun p => ⟨mixedParameterRow p, mixedParameterRow_positive p⟩)
    ⟨fun _ _ he => mixedParameterRow_injective (congrArg Subtype.val he), fun r => by
      obtain ⟨p, hp⟩ := exists_mixed_parameters hv r
      exact ⟨p, Subtype.ext hp⟩⟩

end
end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/MixedRowUnfolding.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer CuspMultiplicity MeasureTheory Set
open scoped MatrixGroups

lemma geometricFourierKernel_continuous (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    Continuous (geometricFourierKernel n m φ c hc hy) := by
  unfold geometricFourierKernel
  exact (((seed_continuous n hφ).comp (continuous_const_smul (scaledInversion c hc))).comp
    (horocyclePoint_continuous hy)).mul (phase_continuous _)

lemma geometricFourierKernel_hasCompactSupport (n m : ℤ) (φ : ℝ → ℂ) {b : ℝ}
    (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    HasCompactSupport (geometricFourierKernel n m φ c hc hy) := by
  let L := y / (b * c ^ 2)
  have hL : 0 ≤ L := (div_pos hy (mul_pos hb (sq_pos_of_ne_zero hc))).le
  apply HasCompactSupport.intro (K := Icc (-(L + 1)) (L + 1)) isCompact_Icc
  intro t ht
  by_contra hn
  have hφ : φ (y / (c ^ 2 * (t ^ 2 + y ^ 2))) ≠ 0 := by
    intro hz
    apply hn
    rw [geometricFourierKernel_explicit, hz, zero_mul, zero_mul]
  have hh := hcut _ hφ
  have hD : 0 < c ^ 2 * (t ^ 2 + y ^ 2) :=
    mul_pos (sq_pos_of_ne_zero hc) (by nlinarith [sq_nonneg t, sq_pos_of_pos hy])
  have hden := (le_div_iff₀ hD).mp hh
  have hsq : t ^ 2 ≤ L := by
    apply (le_div_iff₀ (mul_pos hb (sq_pos_of_ne_zero hc))).mpr
    nlinarith [mul_nonneg (mul_nonneg hb.le (sq_nonneg c)) (sq_nonneg y)]
  have habs : |t| ≤ L + 1 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  exact ht (abs_le.mp habs)

lemma integrable_geometricFourierKernel (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ}
    (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    Integrable (geometricFourierKernel n m φ c hc hy) :=
  (geometricFourierKernel_continuous n m hφ c hc hy).integrable_of_hasCompactSupport
    (geometricFourierKernel_hasCompactSupport n m φ hb hcut c hc hy)

lemma integrable_mixed_seed_fourier {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ}
    (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => seed n φ (r.element hu • horocyclePoint x y hy) * phase (-m) x) := by
  simp_rw [mixed_seed_fourier_factorization r hu hq n m φ hy]
  exact ((integrable_geometricFourierKernel n m hφ hb hcut _ _ hy).comp_add_right _).const_mul _

lemma mixed_rightShift_element {u v : ℕ} (r : Data u v) (hu : 0 < u) (k : ℤ) :
    (r.rightShift k).element hu = r.element hu * realTranslation (k : ℝ) := by
  apply Subtype.ext
  change (r.rightShift k).matrix = r.matrix * !![1, (k : ℝ); 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Data.element, Data.matrix, Data.integralMatrix, Data.rightShift, realTranslation,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring

lemma seed_rightShift {u v : ℕ} (r : Data u v) (hu : 0 < u) (n : ℤ) (φ : ℝ → ℂ)
    (k : ℤ) (z : UpperHalfPlane) :
    seed n φ ((r.rightShift k).element hu • z) = seed n φ (r.element hu • ((k : ℝ) +ᵥ z)) := by
  rw [mixed_rightShift_element, mul_smul, realTranslation_smul]

lemma seed_eq_of_mixedRows {u v : ℕ} (w r s : Data u v) (hu : 0 < u) (hv : 0 < v)
    (he : positiveRepresentative (r.c, r.d) = positiveRepresentative (s.c, s.d))
    (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seed n φ (r.element hu • z) = seed n φ (s.element hu • z) := by
  have hcoset := (relativeElement_cosetRow_iff w r s hu hv).mpr he
  have hh := seed_eq_of_cosetRow_eq n φ hcoset (w.element hu • z)
  rw [← CuspNormalizer.realEmbedding_smul, ← mul_smul, Data.realEmbedding_relativeElement_mul,
    ← CuspNormalizer.realEmbedding_smul, ← mul_smul, Data.realEmbedding_relativeElement_mul] at hh
  exact hh

lemma hasSum_mixed_shifted_fourier {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ}
    (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℤ => fourierCoefficient (fun z => seed n φ ((r.rightShift k).element hu • z)) m hy)
      ((phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) * phase m ((r.d : ℝ) / ((v : ℝ) * r.c))) *
        ∫ t : ℝ, geometricFourierKernel n m φ (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
          (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) hy t) := by
  have hh := (integrable_mixed_seed_fourier r hu hq n m hφ hb hcut hy).hasSum_intervalIntegral_comp_add_int
  have he : (fun k : ℤ => ∫ x in (0 : ℝ)..1,
      seed n φ (r.element hu • horocyclePoint (x + k) y hy) * phase (-m) (x + k)) =
      fun k : ℤ => fourierCoefficient (fun z => seed n φ ((r.rightShift k).element hu • z)) m hy := by
    funext k
    unfold fourierCoefficient
    congr 1
    funext x
    dsimp only
    rw [seed_rightShift, ← horocyclePoint_add_int, phase_add_int]
  rw [he, integral_mixed_seed_fourier r hu hq n m φ hy] at hh
  exact hh

end
end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/MixedModulusBlock.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer MeasureTheory


lemma hasSum_mixed_modulus_fourierBlock {u v : ℕ} (hu : 0 < u) (q : MixedModulus u v) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℤ => ∑ d : (ZMod (v * q.val))ˣ,
      fourierCoefficient (fun z => seed n φ
        ((((mixedRowOfUnit u v q.val q.property.2 d).datum).rightShift k).element hu • z)) m hy)
      (kloostermanSum (v * q.val) m
        (n * ((((ZMod.unitOfIsCoprime (u : ℤ) q.property.2)⁻¹ : (ZMod (v * q.val))ˣ) : ZMod (v * q.val)).val : ℕ)) *
        ∫ t : ℝ, geometricFourierKernel n m φ (Real.sqrt (u : ℝ) * (v * q.val : ℕ))
          (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne'
            (by exact_mod_cast q.property.1.ne')) hy t) := by
  have hq : (v : ℝ) * q.val ≠ 0 := by
    rw [← Nat.cast_mul]
    exact_mod_cast q.property.1.ne'
  let F := ∫ t : ℝ, geometricFourierKernel n m φ (Real.sqrt (u : ℝ) * (v * q.val : ℕ))
    (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne'
      (by exact_mod_cast q.property.1.ne')) hy t
  have hh : HasSum (fun k : ℤ => ∑ d : (ZMod (v * q.val))ˣ,
      fourierCoefficient (fun z => seed n φ
        ((((mixedRowOfUnit u v q.val q.property.2 d).datum).rightShift k).element hu • z)) m hy)
      (∑ d : (ZMod (v * q.val))ˣ,
        (phase n (((mixedRowOfUnit u v q.val q.property.2 d).datum.a : ℝ) / (v * q.val : ℕ)) *
          phase m (((d : ZMod (v * q.val)).val : ℝ) / (v * q.val : ℕ))) * F) := by
    apply hasSum_sum
    intro d hd
    have hc : (mixedRowOfUnit u v q.val q.property.2 d).datum.c = (q.val : ℤ) := rfl
    have hdc : (mixedRowOfUnit u v q.val q.property.2 d).datum.d =
        (((d : ZMod (v * q.val)).val : ℕ) : ℤ) := rfl
    have hqr : (v : ℝ) * (mixedRowOfUnit u v q.val q.property.2 d).datum.c ≠ 0 := by
      simpa only [hc, Int.cast_natCast] using hq
    simpa only [hc, hdc, Int.cast_natCast, Nat.cast_mul, F] using
      hasSum_mixed_shifted_fourier (mixedRowOfUnit u v q.val q.property.2 d).datum hu hqr n m hφ hb hcut hy
  rw [← Finset.sum_mul, sum_mixedRowOfUnit_phase] at hh
  exact hh

end
end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/NormalizedFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped MatrixGroups

noncomputable section

lemma fourierCoefficient_translated_term_hasFiniteSupport {N : ℕ} (hN : 0 < N) (A : SL(2, ℝ)) (n m : ℤ)
    (φ : ℝ → ℂ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    {y : ℝ} (hy : 0 < y) :
    (Function.support (fun q : CuspCoset N => fourierCoefficient (fun z => term n φ q (A • z)) m hy)).Finite := by
  let p := fun x => A • horocyclePoint x y hy
  have hK : IsCompact (p '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image ((continuous_const_smul A).comp (horocyclePoint_continuous hy))
  apply (finite_terms_on_compact hN n φ hb hcut hK).subset
  intro q hq
  by_contra hn
  apply hq
  change fourierCoefficient (fun z => term n φ q (A • z)) m hy = 0
  unfold fourierCoefficient
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have hzero : term n φ q (p x) = 0 := by
    by_contra he
    exact hn ⟨p x, he, ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩⟩
  change term n φ q (p x) * phase (-m) x = 0
  rw [hzero, zero_mul]

lemma fourierCoefficient_translated_series {N : ℕ} (hN : 0 < N) (A : SL(2, ℝ)) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (fun z => series N n φ (A • z)) m hy =
      ∑' q : CuspCoset N, fourierCoefficient (fun z => term n φ q (A • z)) m hy := by
  let p := fun x => A • horocyclePoint x y hy
  have hp : Continuous p := (continuous_const_smul A).comp (horocyclePoint_continuous hy)
  have hK : IsCompact (p '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image hp
  let hf := finite_terms_on_compact hN n φ hb hcut hK
  have hint : ∀ q : CuspCoset N,
      IntegrableOn (fun x => term n φ q (p x) * phase (-m) x) (Set.Ioc (0 : ℝ) 1) := by
    intro q
    have hc : Continuous (fun x => term n φ q (p x) * phase (-m) x) :=
      ((term_continuous n hφ q).comp hp).mul (phase_continuous _)
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have habs : Summable (fun q : CuspCoset N =>
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖term n φ q (p x) * phase (-m) x‖) := by
    apply summable_of_hasFiniteSupport
    change (Function.support (fun q : CuspCoset N =>
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖term n φ q (p x) * phase (-m) x‖)).Finite
    apply hf.subset
    intro q hq
    by_contra hn
    apply hq
    change (∫ x in Set.Ioc (0 : ℝ) 1, ‖term n φ q (p x) * phase (-m) x‖) = 0
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hzero : term n φ q (p x) = 0 := by
      by_contra he
      exact hn ⟨p x, he, ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩⟩
    simp only [hzero, zero_mul, norm_zero]
  simp only [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    (∫ x in Set.Ioc (0 : ℝ) 1, series N n φ (p x) * phase (-m) x) =
        ∫ x in Set.Ioc (0 : ℝ) 1, ∑' q : CuspCoset N, term n φ q (p x) * phase (-m) x := by
      congr 1
      funext x
      exact (tsum_mul_right : (∑' q : CuspCoset N, term n φ q (p x) * phase (-m) x) =
        (∑' q : CuspCoset N, term n φ q (p x)) * phase (-m) x).symm
    _ = ∑' q : CuspCoset N, ∫ x in Set.Ioc (0 : ℝ) 1, term n φ q (p x) * phase (-m) x :=
      (integral_tsum_of_summable_integral_norm hint habs).symm

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/MixedFourierParameters.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer CuspMultiplicity


lemma mixedPositiveRow_first_pos {u v : ℕ} (hu : 1 < u) (r : MixedPositiveRow u v) : 0 < r.val.1 := by
  have hn := r.datum.c_ne_zero_of_one_lt_u hu
  have hz : r.val.1 ≠ 0 := hn
  exact lt_of_le_of_ne r.property.2.first_nonneg (Ne.symm hz)

def mixedNondiagonalEquiv {u v : ℕ} (hu : 1 < u) : MixedNondiagonalRow u v ≃ MixedPositiveRow u v where
  toFun := Subtype.val
  invFun r := ⟨r, mixedPositiveRow_first_pos hu r⟩
  left_inv _ := rfl
  right_inv _ := rfl

def mixedParametersCosetEquiv {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v) :
    MixedRowParameters u v ≃ CuspCoset (u * v) :=
  (mixedRowDecompositionEquiv hv).trans ((mixedNondiagonalEquiv hu).trans
    (MixedPositiveRow.equiv w (by omega) hv))

def mixedParameterData {u v : ℕ} (p : MixedRowParameters u v) : Data u v :=
  ((mixedRowOfUnit u v p.1.val p.1.property.2 p.2.1).datum).rightShift p.2.2

lemma term_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n : ℤ) (φ : ℝ → ℂ) (p : MixedRowParameters u v) (z : UpperHalfPlane) :
    term n φ (mixedParametersCosetEquiv w hu hv p) (w.element (by omega) • z) =
      seed n φ ((mixedParameterData p).element (by omega) • z) := by
  change term n φ (MixedPositiveRow.coset w (mixedParameterRow p)) (w.element (by omega) • z) = _
  rw [MixedPositiveRow.term_coset]
  apply seed_eq_of_mixedRows w _ _ (by omega) hv
  exact congrArg positiveRepresentative (MixedPositiveRow.datum_row (mixedParameterRow p))

lemma fourierCoefficient_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (φ : ℝ → ℂ) (p : MixedRowParameters u v) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (fun z => term n φ (mixedParametersCosetEquiv w hu hv p) (w.element (by omega) • z)) m hy =
      fourierCoefficient (fun z => seed n φ ((mixedParameterData p).element (by omega) • z)) m hy := by
  simp only [fourierCoefficient, term_mixedParameters]

lemma fourierCoefficient_series_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (fun z => series (u * v) n φ (w.element (by omega) • z)) m hy =
      ∑' p : MixedRowParameters u v,
        fourierCoefficient (fun z => seed n φ ((mixedParameterData p).element (by omega) • z)) m hy := by
  rw [fourierCoefficient_translated_series (Nat.mul_pos (by omega) hv) (w.element (by omega)) n m hφ hb hcut hy]
  rw [← (mixedParametersCosetEquiv w hu hv).tsum_eq]
  congr 1
  funext p
  exact fourierCoefficient_mixedParameters w hu hv n m φ p hy

lemma fourierCoefficient_mixedParameters_hasFiniteSupport {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (φ : ℝ → ℂ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    {y : ℝ} (hy : 0 < y) :
    (Function.support (fun p : MixedRowParameters u v =>
      fourierCoefficient (fun z => seed n φ ((mixedParameterData p).element (by omega) • z)) m hy)).Finite := by
  apply Set.Finite.of_injOn (f := mixedParametersCosetEquiv w hu hv)
    (t := Function.support (fun q : CuspCoset (u * v) =>
      fourierCoefficient (fun z => term n φ q (w.element (by omega) • z)) m hy))
  · intro p hp
    rwa [Function.mem_support, fourierCoefficient_mixedParameters]
  · exact (mixedParametersCosetEquiv w hu hv).injective.injOn
  · exact fourierCoefficient_translated_term_hasFiniteSupport (Nat.mul_pos (by omega) hv)
      (w.element (by omega)) n m φ hb hcut hy

end
end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/MixedGeometricExpansion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer


theorem fourierCoefficient_series_mixed_geometric {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (fun z => series (u * v) n φ (w.element (by omega) • z)) m hy =
      ∑' q : MixedModulus u v,
        kloostermanSum (v * q.val) m
          (n * ((((ZMod.unitOfIsCoprime (u : ℤ) q.property.2)⁻¹ : (ZMod (v * q.val))ˣ) : ZMod (v * q.val)).val : ℕ)) *
          ∫ t : ℝ, geometricFourierKernel n m φ (Real.sqrt (u : ℝ) * (v * q.val : ℕ))
            (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < u by omega))).ne'
              (by exact_mod_cast q.property.1.ne')) hy t := by
  classical
  let F : MixedRowParameters u v → ℂ := fun p =>
    fourierCoefficient (fun z => seed n φ ((mixedParameterData p).element (by omega) • z)) m hy
  have hF : Summable F := summable_of_hasFiniteSupport
    (fourierCoefficient_mixedParameters_hasFiniteSupport w hu hv n m φ hb hcut hy)
  rw [fourierCoefficient_series_mixedParameters w hu hv n m hφ hb hcut hy]
  change (∑' p, F p) = _
  rw [hF.tsum_sigma]
  apply tsum_congr
  intro q
  have hq := hF.sigma_factor q
  rw [hq.tsum_prod, tsum_fintype]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun d hd => hq.prod_factor d)]
  exact (hasSum_mixed_modulus_fourierBlock (by omega) q n m hφ hb hcut hy).tsum_eq

end
end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/RealGramKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

def realGramKernel (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℝ) (p : ℝ × ℝ) : ℂ :=
  (1 / p.1 ^ 2 : ℝ) • (φ p.1 * conj (rationalGeometricKernel m n ψ q p.1 p.2))

lemma realGramKernel_support {b B c : ℝ} (hb : 0 < b) (hc : 0 < c) (n m : ℤ)
    (φ ψ : ℝ → ℂ) (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) (q : ℝ) (hq : 1 ≤ q)
    {p : ℝ × ℝ} (hp : realGramKernel n m φ ψ q p ≠ 0) : p ∈ gramBox b B c := by
  have hφ : φ p.1 ≠ 0 := by
    intro hzero
    apply hp
    simp only [realGramKernel, hzero, zero_mul, smul_zero]
  have hy := hφcut p.1 hφ
  have hypos : 0 < p.1 := hb.trans_le hy.1
  have hq1 : (1 : ℝ) ≤ q := hq
  have hq2 : (1 : ℝ) ≤ q ^ 2 := by nlinarith
  let D := q ^ 2 * (p.2 ^ 2 + p.1 ^ 2)
  have hD : 0 < D := mul_pos (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hq)) (by nlinarith [sq_nonneg p.2, sq_pos_of_pos hypos])
  have hψ : ψ (p.1 / D) ≠ 0 := by
    intro hzero
    apply hp
    change (1 / p.1 ^ 2 : ℝ) •
      (φ p.1 * conj (ψ (p.1 / D) * phase m (-p.2 / D) * phase (-n) p.2)) = 0
    rw [hzero, zero_mul, zero_mul, map_zero, mul_zero, smul_zero]
  have hden := (le_div_iff₀ hD).1 (hψcut _ hψ)
  have hbase : p.2 ^ 2 ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq2) (sq_nonneg p.2),
      mul_nonneg (sq_nonneg q) (sq_nonneg p.1)]
  have hsq : p.2 ^ 2 ≤ B / c := by
    apply (le_div_iff₀ hc).2
    nlinarith [mul_le_mul_of_nonneg_left hbase hc.le]
  have habs : |p.2| ≤ B / c + 1 := by
    have hB : 0 < B := hypos.trans_le hy.2
    nlinarith [sq_abs p.2, sq_nonneg (|p.2| - 1), div_nonneg hB.le hc.le]
  exact ⟨hy, abs_le.mp habs⟩

lemma continuousOn_realGramKernel (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℝ) (hq : 1 ≤ q) {b : ℝ} (hb : 0 < b) (B c : ℝ) :
    ContinuousOn (realGramKernel n m φ ψ q) (gramBox b B c) := by
  have hyne : ∀ p ∈ gramBox b B c, p.1 ^ 2 ≠ 0 := by
    intro p hp
    exact pow_ne_zero 2 (hb.trans_le hp.1.1).ne'
  have hDne : ∀ p ∈ gramBox b B c, q ^ 2 * (p.2 ^ 2 + p.1 ^ 2) ≠ 0 := by
    intro p hp
    have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
    exact mul_ne_zero (pow_ne_zero 2 hq0) (by nlinarith [sq_nonneg p.2, sq_pos_of_pos (hb.trans_le hp.1.1)])
  unfold realGramKernel rationalGeometricKernel phase
  fun_prop (disch := first | (intro p hp; first | exact hyne p hp | exact hDne p hp) | assumption)

lemma integrable_realGramKernel (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℝ) (hq : 1 ≤ q) {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) :
    Integrable (realGramKernel n m φ ψ q) := by
  have hK : IsCompact (gramBox b B c) := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn (realGramKernel n m φ ψ q) (gramBox b B c) :=
    (continuousOn_realGramKernel n m hφ hψ q hq hb B c).integrableOn_compact hK
  apply hi.integrable_of_forall_notMem_eq_zero
  intro p hp
  by_contra hne
  exact hp (realGramKernel_support hb hc n m φ ψ hφcut hψcut q hq hne)

lemma integral_realGramKernel_horizontal (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℝ) (y : ℝ) :
    (∫ t : ℝ, realGramKernel n m φ ψ q (y, t)) =
      (1 / y ^ 2 : ℝ) • (φ y * conj (∫ t : ℝ, rationalGeometricKernel m n ψ q y t)) := by
  unfold realGramKernel
  dsimp only
  rw [integral_smul, integral_const_mul, integral_conj]

lemma integrable_realGram_height (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℝ) (hq : 1 ≤ q) {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) :
    Integrable (fun y => (1 / y ^ 2 : ℝ) •
      (φ y * conj (∫ t : ℝ, rationalGeometricKernel m n ψ q y t))) := by
  have hi : Integrable (realGramKernel n m φ ψ q) ((volume : Measure ℝ).prod volume) :=
    integrable_realGramKernel n m hφ hψ q hq hb hc hφcut hψcut
  have hh := hi.integral_prod_left
  simpa only [integral_realGramKernel_horizontal] using hh

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/MixedFiniteModuli.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer MeasureTheory


def mixedRealModulus {u v : ℕ} (q : MixedModulus u v) : ℝ := Real.sqrt (u : ℝ) * (v * q.val : ℕ)

lemma mixedRealModulus_one_le {u v : ℕ} (hu : 0 < u) (q : MixedModulus u v) : 1 ≤ mixedRealModulus q := by
  have hs : 1 ≤ Real.sqrt (u : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ u by exact_mod_cast hu)
  have hq : (1 : ℝ) ≤ (v * q.val : ℕ) := by exact_mod_cast q.property.1
  unfold mixedRealModulus
  nlinarith

lemma mixedRealModulus_ne_zero {u v : ℕ} (hu : 0 < u) (q : MixedModulus u v) : mixedRealModulus q ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one (mixedRealModulus_one_le hu q)).ne'

def mixedKloostermanSum {u v : ℕ} (q : MixedModulus u v) (n m : ℤ) : ℂ :=
  kloostermanSum (v * q.val) m
    (n * ((((ZMod.unitOfIsCoprime (u : ℤ) q.property.2)⁻¹ : (ZMod (v * q.val))ˣ) : ZMod (v * q.val)).val : ℕ))

def mixedActiveModuli (u v : ℕ) (b c : ℝ) : Set (MixedModulus u v) :=
  {q | b * c * mixedRealModulus q ^ 2 ≤ 1}

lemma finite_mixedActiveModuli {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (mixedActiveModuli u v b c).Finite := by
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / (b * c))
  apply Set.Finite.of_injOn (f := fun q : MixedModulus u v => q.val) (t := Set.Iio R)
  · intro q hq
    change b * c * mixedRealModulus q ^ 2 ≤ 1 at hq
    have hs : 1 ≤ Real.sqrt (u : ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ u by exact_mod_cast hu)
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
    have hq0 : (0 : ℝ) ≤ q.val := Nat.cast_nonneg _
    have hqv : (q.val : ℝ) ≤ ((v * q.val : ℕ) : ℝ) := by push_cast; nlinarith
    have hqvr : ((v * q.val : ℕ) : ℝ) ≤ mixedRealModulus q := by
      unfold mixedRealModulus
      nlinarith [(Nat.cast_nonneg (v * q.val) : (0 : ℝ) ≤ (v * q.val : ℕ))]
    have hreal := mixedRealModulus_one_le hu q
    have hsq : (q.val : ℝ) ≤ mixedRealModulus q ^ 2 := by nlinarith [hqv.trans hqvr]
    have hbound : (q.val : ℝ) ≤ 1 / (b * c) := by
      apply (le_div_iff₀ (mul_pos hb hc)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hsq (mul_pos hb hc).le]
    exact_mod_cast hbound.trans_lt hR
  · exact Subtype.val_injective.injOn
  · exact Set.finite_Iio R

def mixedActiveModuliFinset {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Finset (MixedModulus u v) := (finite_mixedActiveModuli hu hv hb hc).toFinset

lemma mixed_geometric_kernel_zero_of_inactive {u v : ℕ} (hu : 0 < u) (n m : ℤ) (φ : ℝ → ℂ)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hcut : ∀ y, φ y ≠ 0 → c ≤ y)
    (q : MixedModulus u v) (hq : q ∉ mixedActiveModuli u v b c) {y : ℝ} (hyb : b ≤ y) (t : ℝ) :
    geometricFourierKernel n m φ (mixedRealModulus q) (mixedRealModulus_ne_zero hu q) (hb.trans_le hyb) t = 0 := by
  have hh : 1 < b * c * mixedRealModulus q ^ 2 := lt_of_not_ge hq
  have hhigh : 1 < c * mixedRealModulus q ^ 2 * y := by
    have hmul := mul_le_mul_of_nonneg_left hyb (mul_nonneg hc.le (sq_nonneg (mixedRealModulus q)))
    nlinarith
  exact geometricFourierKernel_eq_zero_of_high n m φ hc hcut _ _ _ hhigh t

theorem fourierCoefficient_series_mixed_geometric_finite {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hcut : ∀ y, φ y ≠ 0 → c ≤ y) {y : ℝ} (hyb : b ≤ y) :
    fourierCoefficient (fun z => series (u * v) n φ (w.element (by omega) • z)) m (hb.trans_le hyb) =
      ∑ q ∈ mixedActiveModuliFinset (by omega : 0 < u) hv hb hc,
        mixedKloostermanSum q n m * ∫ t : ℝ,
          geometricFourierKernel n m φ (mixedRealModulus q) (mixedRealModulus_ne_zero (by omega) q) (hb.trans_le hyb) t := by
  rw [fourierCoefficient_series_mixed_geometric w hu hv n m hφ hc hcut]
  apply tsum_eq_sum
  intro q hq
  have hi : q ∉ mixedActiveModuli u v b c := by
    simpa only [mixedActiveModuliFinset, Set.Finite.mem_toFinset] using hq
  have he := mixed_geometric_kernel_zero_of_inactive (by omega : 0 < u) n m φ hb hc hcut q hi hyb
  simp only [mixedRealModulus] at he
  simp_rw [he]
  simp

end
end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/KloostermanReality.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

open scoped ComplexConjugate

lemma star_stdAddChar {q : ℕ} [NeZero q] (z : ZMod q) :
    star (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  change conj ((ZMod.toCircle z : Circle) : ℂ) = ((ZMod.toCircle (-z) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem star_kloostermanSum (q : ℕ) [NeZero q] (m n : ℤ) :
    star (kloostermanSum q m n) = kloostermanSum q m n := by
  classical
  unfold kloostermanSum
  change (starRingEnd ℂ) (∑ u : (ZMod q)ˣ,
    ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q) + (n : ZMod q) * (↑u⁻¹ : ZMod q))) = _
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.neg ((ZMod q)ˣ))
  intro u
  change star (ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q) +
      (n : ZMod q) * (↑u⁻¹ : ZMod q))) =
    ZMod.stdAddChar ((m : ZMod q) * (-(u : ZMod q)) + (n : ZMod q) * (-(↑u⁻¹ : ZMod q)))
  rw [star_stdAddChar]
  congr 1
  ring

theorem star_mixedKloostermanSum {u v : ℕ} (q : MixedModulus u v) (m n : ℤ) :
    star (mixedKloostermanSum q m n) = mixedKloostermanSum q m n := by
  unfold mixedKloostermanSum
  exact star_kloostermanSum _ _ _

end
end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/ClassicalDI/Bessel/KLower.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open MeasureTheory Set Real Erdos287.SpectralKernel

def cutoff (u : ℝ) : ℝ := log (1 / (10 * u))

lemma cutoff_nonneg {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 100) : 0 ≤ cutoff u := by
  apply log_nonneg
  apply (le_div_iff₀ (by positivity : 0 < 10 * u)).mpr
  nlinarith

lemma exp_four_lt_sixty : exp (4 : ℝ) < 60 := by
  have h : exp (1 : ℝ) < 2.72 := lt_trans exp_one_lt_d9 (by norm_num)
  calc
    exp (4 : ℝ) = exp (1 : ℝ) ^ 4 := by rw [← exp_nat_mul]; norm_num
    _ < (2.72 : ℝ) ^ 4 := by gcongr
    _ < 60 := by norm_num

lemma exp_order_log_ten_le_two {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    exp (r * log 10) ≤ 2 := by
  have hl : log (10 : ℝ) ≤ 4 * log 2 := by
    calc
      log (10 : ℝ) ≤ log ((2 : ℝ) ^ 4) := log_le_log (by norm_num) (by norm_num)
      _ = 4 * log 2 := by rw [log_pow]; norm_num
  have hl' : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  calc
    exp (r * log 10) ≤ exp (log 2) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hl hr]
    _ = 2 := exp_log (by norm_num)

lemma exp_cutoff {u : ℝ} (hu : 0 < u) : exp (cutoff u) = 1 / (10 * u) :=
  exp_log (by positivity)

lemma exp_neg_cutoff {u : ℝ} (hu : 0 < u) : exp (-cutoff u) = 10 * u := by
  rw [exp_neg, exp_cutoff hu]
  field_simp

lemma argument_mul_cosh_le_four {u s t : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 100)
    (hs : s ∈ Icc u (2 * u)) (ht : t ∈ Icc (cutoff u) (cutoff u + 1)) :
    2 * π * s * cosh t ≤ 4 := by
  have he : exp t ≤ 3 / (10 * u) := by
    calc
      exp t ≤ exp (cutoff u + 1) := exp_le_exp.mpr ht.2
      _ = 1 / (10 * u) * exp 1 := by rw [exp_add, exp_cutoff hu]
      _ ≤ 1 / (10 * u) * 3 := by gcongr; exact exp_one_lt_three.le
      _ = 3 / (10 * u) := by ring
  have he' : exp (-t) ≤ 10 * u := by
    calc
      exp (-t) ≤ exp (-cutoff u) := exp_le_exp.mpr (neg_le_neg ht.1)
      _ = 10 * u := exp_neg_cutoff hu
  have hc : cosh t ≤ (3 / (10 * u) + 10 * u) / 2 := by rw [cosh_eq]; linarith
  have hp : π ≤ 22 / 7 := by linarith [pi_lt_d4]
  have hs0 : 0 ≤ s := hu.le.trans hs.1
  have hx : 0 ≤ (3 / (10 * u) + 10 * u) / 2 := by positivity
  calc
    2 * π * s * cosh t ≤ 2 * (22 / 7) * (2 * u) * ((3 / (10 * u) + 10 * u) / 2) := by
      gcongr
      exact hs.2
    _ ≤ 4 := by
      field_simp
      nlinarith [sq_nonneg u]

lemma rpow_le_two_exp_cutoff {r u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hu : 0 < u) : u ^ (-r) ≤ 2 * exp (r * cutoff u) := by
  have hid : u ^ (-r) = exp (r * cutoff u) * exp (r * log 10) := by
    rw [rpow_def_of_pos hu, ← exp_add]
    congr 1
    unfold cutoff
    rw [log_div (by norm_num) (by positivity), log_one, log_mul (by norm_num) hu.ne']
    ring
  rw [hid]
  nlinarith [exp_order_log_ten_le_two hr hr', exp_pos (r * cutoff u)]

theorem integrand_lower_bound {r u s t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) (hs : s ∈ Icc u (2 * u))
    (ht : t ∈ Icc (cutoff u) (cutoff u + 1)) :
    u ^ (-r) / 250 ≤ integrand r (2 * π * s) t := by
  have he : (1 : ℝ) / 60 ≤ exp (-(2 * π * s) * cosh t) := by
    have h := argument_mul_cosh_le_four hu hu' hs ht
    have h' : exp (-4 : ℝ) ≤ exp (-(2 * π * s) * cosh t) := exp_le_exp.mpr (by linarith)
    have h60 : (1 : ℝ) / 60 ≤ exp (-4 : ℝ) := by
      rw [exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) exp_four_lt_sixty.le
    exact h60.trans h'
  have hc : u ^ (-r) / 4 ≤ cosh (r * t) := by
    have hx := rpow_le_two_exp_cutoff hr hr' hu
    have hx' : exp (r * cutoff u) ≤ exp (r * t) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 hr)
    rw [cosh_eq]
    nlinarith [exp_pos (-(r * t))]
  have hp : 0 ≤ u ^ (-r) := rpow_nonneg hu.le _
  unfold integrand
  have hh := mul_le_mul he hc (by positivity : 0 ≤ u ^ (-r) / 4) (exp_pos _).le
  nlinarith

theorem truncated_integral_lower_bound {r u s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) (hs : s ∈ Icc u (2 * u)) :
    u ^ (-r) / 250 ≤
      ∫ t in cutoff u..cutoff u + 1, integrand r (2 * π * s) t := by
  calc
    u ^ (-r) / 250 = ∫ _t in cutoff u..cutoff u + 1, u ^ (-r) / 250 := by simp
    _ ≤ ∫ t in cutoff u..cutoff u + 1, integrand r (2 * π * s) t := by
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((continuous_integrand _ _).intervalIntegrable _ _)
      exact fun t ht ↦ integrand_lower_bound hr hr' hu hu' hs ht

theorem truncated_integral_le_K {r u s : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 100)
    (hs : s ∈ Icc u (2 * u)) :
    (∫ t in cutoff u..cutoff u + 1, integrand r (2 * π * s) t) ≤ K r (2 * π * s) := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_mono_set
    (integrable_integrand r (mul_pos (mul_pos (by norm_num) pi_pos) (hu.trans_le hs.1)))
    (.of_forall fun t ↦ integrand_nonneg _ _ t)
  exact .of_forall fun t ht ↦ (cutoff_nonneg hu hu').trans ht.1

theorem K_lower_bound {r u s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) (hs : s ∈ Icc u (2 * u)) :
    u ^ (-r) / 250 ≤ K r (2 * π * s) :=
  (truncated_integral_lower_bound hr hr' hu hu' hs).trans (truncated_integral_le_K hu hu' hs)

end
end Erdos287.ClassicalDI.Bessel
end

-- Source: Erdos287/ClassicalDI/Bessel/ProbeLower.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section
open MeasureTheory Set Erdos287.SpectralProbe

theorem besselAverage_lower {r u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) : u ^ (-r) / 250 ≤ besselAverage r u := by
  have hmass : (∫ s in Ioi (0 : ℝ), probeR (s / u) * (u ^ (-r) / 250) / s) = u ^ (-r) / 250 := by
    have heq (s : ℝ) : probeR (s / u) * (u ^ (-r) / 250) / s =
        (u ^ (-r) / 250) * (probeR (s / u) / s) := by ring
    simp_rw [heq]
    rw [integral_const_mul, scaledProbe_mass hu, mul_one]
  rw [← hmass]
  apply integral_mono_ae (integrable_probe_times hu continuousOn_const) (integrable_besselAverage r hu)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  by_cases hz : probeR (s / u) = 0
  · simp only [hz, zero_mul, zero_div, le_refl]
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (K_lower_bound hr hr' hu hu'
        (probeR_scaled_support hu hz)) (probeR_nonneg _)) hs.le

theorem weighted_besselAverage_lower {N : ℕ} (hN : 0 < N) {P r : ℝ} (hP : 0 < P)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (max (1 : ℝ) ((N : ℝ) / P)) ^ r / 250 ≤ besselAverage r (probeHeight N P) := by
  let u := probeHeight N P
  have hu : 0 < u := probeHeight_pos hN hP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hu1 : u ≤ 1 := (probeHeight_le N P).trans (by norm_num)
  have hone : (1 : ℝ) ≤ u⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hu).mpr (by simpa using hu1)
  have hprod := mul_le_mul_of_nonneg_left (min_le_right (1 / 100 : ℝ) (P / N))
    (div_pos hN0 hP).le
  have hcancel : ((N : ℝ) / P) * (P / N) = 1 := by field_simp
  rw [hcancel] at hprod
  have hratio : (N : ℝ) / P ≤ u⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hu).mpr hprod
  have hpow := Real.rpow_le_rpow (le_trans zero_le_one (le_max_left (1 : ℝ) ((N : ℝ) / P)))
    (max_le hone hratio) hr
  rw [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at hpow
  exact (div_le_div_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 250)).trans
    (besselAverage_lower hr hr' hu (probeHeight_le N P))

theorem besselAverage_pos {N : ℕ} (hN : 0 < N) {P r : ℝ} (hP : 0 < P)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) : 0 < besselAverage r (probeHeight N P) :=
  (div_pos (Real.rpow_pos_of_pos (probeHeight_pos hN hP) _) (by norm_num)).trans_le
    (besselAverage_lower hr hr' (probeHeight_pos hN hP) (probeHeight_le N P))

theorem weighted_besselAverage_square {N : ℕ} (hN : 0 < N) {P r : ℝ} (hP : 0 < P)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * r) ≤ 62500 * besselAverage r (probeHeight N P) ^ 2 := by
  have h := weighted_besselAverage_lower hN hP hr hr'
  have hm : (max (1 : ℝ) ((N : ℝ) / P)) ^ r ≤ 250 * besselAverage r (probeHeight N P) :=
    by simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 250)).mp h
  have hs := pow_le_pow_left₀ (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) hm 2
  have heq : (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * r) =
      ((max (1 : ℝ) ((N : ℝ) / P)) ^ r) ^ 2 := by
    rw [← Real.rpow_mul_natCast (le_trans zero_le_one (le_max_left _ _))]
    congr 1
    push_cast
    ring
  rw [heq]
  nlinarith only [hs]

end
end Erdos287.ClassicalDI.Bessel
end

