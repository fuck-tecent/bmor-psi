import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack14
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack16
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack23
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack24
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 35 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
Third-party copyright notices of the segments in this file:
  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-/

-- Source: Erdos287/KuznetsovRadial/WatsonIdentity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal

private theorem pk628eb4_scalarODE_wholeLine {V f f' g g' : ℝ → ℂ} (hV : Continuous V)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hfp : ∀ t, HasDerivAt f' (V t * f t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hgp : ∀ t, HasDerivAt g' (V t * g t) t)
    (h0 : f 0 = g 0) (h0p : f' 0 = g' 0) : ∀ t, f t = g t := by
  intro t
  let lo := min 0 t - 1
  let hi := max 0 t + 1
  have h0lo : lo < 0 := by dsimp [lo]; linarith [min_le_left (0 : ℝ) t]
  have htlo : lo < t := by dsimp [lo]; linarith [min_le_right (0 : ℝ) t]
  have h0hi : 0 < hi := by dsimp [hi]; linarith [le_max_left (0 : ℝ) t]
  have hthi : t < hi := by dsimp [hi]; linarith [le_max_right (0 : ℝ) t]
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hV.norm.continuousOn (s := Icc lo hi))
  let L : ℝ≥0 := ⟨max 1 C, zero_le_one.trans (le_max_left 1 C)⟩
  have hv (s : ℝ) (hs : s ∈ Ioo lo hi) :
      LipschitzOnWith L (fun x : ℂ × ℂ => (x.2, V s * x.1)) univ := by
    apply (ScalarODE.system_lipschitz (V s) (le_max_left 1 C) ?_).lipschitzOnWith
    exact (hC (mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩)).trans (le_max_right 1 C)
  have hF (s : ℝ) (_hs : s ∈ Ioo lo hi) :
      HasDerivAt (fun s => (f s, f' s)) (f' s, V s * f s) s ∧ (f s, f' s) ∈ univ :=
    ⟨(hf s).prodMk (hfp s), mem_univ _⟩
  have hG (s : ℝ) (_hs : s ∈ Ioo lo hi) :
      HasDerivAt (fun s => (g s, g' s)) (g' s, V s * g s) s ∧ (g s, g' s) ∈ univ :=
    ⟨(hg s).prodMk (hgp s), mem_univ _⟩
  exact congrArg Prod.fst
    (ODE_solution_unique_of_mem_Ioo hv ⟨h0lo, h0hi⟩ hF hG (Prod.ext h0 h0p) ⟨htlo, hthi⟩)

theorem watsonIntegral_eq_K_product (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    watsonIntegral ν b t = BesselTransform.K ν (watsonA b t) * BesselTransform.K ν b := by
  let g : ℝ → ℂ := fun s => BesselTransform.K ν (watsonA b s) * BesselTransform.K ν b
  let gp : ℝ → ℂ := fun s => (watsonA b s : ℂ) *
    BesselConnection.firstDerivative ν (watsonA b s) * BesselTransform.K ν b
  have hg (s : ℝ) : HasDerivAt g (gp s) s := by
    have hs : 0 < watsonA b s := by unfold watsonA; positivity
    convert! ((BesselConnection.hasDerivAt_K ν hs).scomp s
      (hasDerivAt_watsonA b s)).mul_const (BesselTransform.K ν b) using 1
  have hgp (s : ℝ) : HasDerivAt gp
      (((watsonA b s : ℂ) ^ 2 + ν ^ 2) * g s) s := by
    have hs : 0 < watsonA b s := by unfold watsonA; positivity
    have hD := (BesselConnection.hasDerivAt_firstDerivative ν hs).scomp s
      (hasDerivAt_watsonA b s)
    convert! (((hasDerivAt_watsonA b s).ofReal_comp.mul hD).mul_const
      (BesselTransform.K ν b)) using 1
    simp only [g, Complex.real_smul, Function.comp_apply]
    linear_combination -(BesselTransform.K ν b) * BesselConnection.K_bessel_equation ν hs
  apply pk628eb4_scalarODE_wholeLine (V := fun s => (watsonA b s : ℂ) ^ 2 + ν ^ 2)
    (f' := watsonFirstIntegral ν b) (g' := gp) (by unfold watsonA; fun_prop)
    (hasDerivAt_watsonIntegral ν hb) (hasDerivAt_watsonFirstIntegral_ODE ν hb) hg hgp
    ?_ ?_ t
  · simpa only [g, watsonA, Real.exp_zero, mul_one] using watsonIntegral_zero ν hb
  · rw [watsonFirstIntegral_zero ν hb]
    simp only [gp, watsonA, Real.exp_zero, mul_one]
    ring

def watsonProductKernel (ν : ℂ) (a b u : ℝ) : ℂ :=
  BesselTransform.K (2 * ν) (2 * Real.sqrt (a * b) * Real.cosh u) *
    Complex.exp (Complex.I * (((a - b) * Real.sinh u : ℝ) : ℂ))

private lemma pk628eb4_watson_log_parameters {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    watsonA b (Real.log (a / b)) = a ∧
      watsonC b (Real.log (a / b)) = 2 * Real.sqrt (a * b) := by
  have hA : watsonA b (Real.log (a / b)) = a := by
    rw [watsonA, Real.exp_log (div_pos ha hb)]
    field_simp
  refine ⟨hA, ?_⟩
  have hC := watsonC_sq b (Real.log (a / b))
  rw [hA] at hC
  have hcpos : 0 < watsonC b (Real.log (a / b)) := by unfold watsonC; positivity
  nlinarith [Real.sq_sqrt (mul_nonneg ha.le hb.le), Real.sqrt_nonneg (a * b)]

private lemma pk628eb4_watsonProductKernel_eq_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ν : ℂ) : watsonProductKernel ν a b = watsonKernel ν b (Real.log (a / b)) := by
  obtain ⟨hA, hC⟩ := pk628eb4_watson_log_parameters ha hb
  ext u
  simp only [watsonProductKernel, watsonKernel, watsonPhase, watsonArgument, hA, hC]
  exact mul_comm _ _

theorem integral_watsonProductKernel (ν : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u : ℝ, watsonProductKernel ν a b u) = BesselTransform.K ν a * BesselTransform.K ν b := by
  rw [pk628eb4_watsonProductKernel_eq_log ha hb]
  change watsonIntegral ν b (Real.log (a / b)) = _
  rw [watsonIntegral_eq_K_product ν hb, (pk628eb4_watson_log_parameters ha hb).1]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/InverseWatsonKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def inverseWatsonRoot (s : ℝ) : ℝ := Real.sqrt (1 + s ^ 2)

def inverseWatsonKernel (ν : ℂ) (p s : ℝ) : ℂ :=
  BesselTransform.K (2 * ν) (p * inverseWatsonRoot s) / (inverseWatsonRoot s : ℂ)

def inverseWatsonFirst (ν : ℂ) (p s : ℝ) : ℂ :=
  ((p : ℂ) * (s : ℂ) / (inverseWatsonRoot s : ℂ) ^ 2) *
      BesselConnection.firstDerivative (2 * ν) (p * inverseWatsonRoot s) -
    ((s : ℂ) / (inverseWatsonRoot s : ℂ) ^ 3) *
      BesselTransform.K (2 * ν) (p * inverseWatsonRoot s)

def inverseWatsonSecond (ν : ℂ) (p s : ℝ) : ℂ :=
  ((p : ℂ) ^ 2 * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 3) *
      BesselConnection.secondDerivative (2 * ν) (p * inverseWatsonRoot s) +
    ((p : ℂ) / (inverseWatsonRoot s : ℂ) ^ 2 -
      3 * (p : ℂ) * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 4) *
        BesselConnection.firstDerivative (2 * ν) (p * inverseWatsonRoot s) +
    (3 * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 5 -
      1 / (inverseWatsonRoot s : ℂ) ^ 3) *
        BesselTransform.K (2 * ν) (p * inverseWatsonRoot s)

lemma inverseWatsonRoot_pos (s : ℝ) : 0 < inverseWatsonRoot s := by
  unfold inverseWatsonRoot
  positivity

lemma inverseWatsonRoot_sq (s : ℝ) : inverseWatsonRoot s ^ 2 = 1 + s ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma inverseWatsonRoot_ge_one (s : ℝ) : 1 ≤ inverseWatsonRoot s := by
  nlinarith [inverseWatsonRoot_pos s, inverseWatsonRoot_sq s, sq_nonneg s]

lemma inverseWatsonRoot_ge_abs (s : ℝ) : |s| ≤ inverseWatsonRoot s := by
  nlinarith [inverseWatsonRoot_pos s, inverseWatsonRoot_sq s, sq_abs s, abs_nonneg s]

lemma hasDerivAt_inverseWatsonRoot (s : ℝ) :
    HasDerivAt inverseWatsonRoot (s / inverseWatsonRoot s) s := by
  have hsq : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * s) s := by
    convert! ((hasDerivAt_id s).pow 2).const_add 1 using 1 <;> simp
  convert! (Real.hasDerivAt_sqrt (show 1 + s ^ 2 ≠ 0 by positivity)).comp s hsq using 1
  unfold inverseWatsonRoot
  ring

theorem hasDerivAt_inverseWatsonKernel (ν : ℂ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    HasDerivAt (inverseWatsonKernel ν p) (inverseWatsonFirst ν p s) s := by
  have hz := hasDerivAt_inverseWatsonRoot s
  have hK := (BesselConnection.hasDerivAt_K (2 * ν) (mul_pos hp (inverseWatsonRoot_pos s))).scomp s
    (hz.const_mul p)
  have hzc : (inverseWatsonRoot s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inverseWatsonRoot_pos s).ne'
  convert! hK.div hz.ofReal_comp hzc using 1
  simp only [inverseWatsonFirst, Function.comp_apply, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_div]
  field_simp

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_inverseWatsonFirst (ν : ℂ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    HasDerivAt (inverseWatsonFirst ν p) (inverseWatsonSecond ν p s) s := by
  have hz := (hasDerivAt_inverseWatsonRoot s).ofReal_comp
  have hs := (Complex.ofRealCLM.hasDerivAt (x := s))
  have harg := (hasDerivAt_inverseWatsonRoot s).const_mul p
  have hK := (BesselConnection.hasDerivAt_K (2 * ν) (mul_pos hp (inverseWatsonRoot_pos s))).scomp s harg
  have hD := (BesselConnection.hasDerivAt_firstDerivative (2 * ν) (mul_pos hp (inverseWatsonRoot_pos s))).scomp s harg
  have hzc : (inverseWatsonRoot s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inverseWatsonRoot_pos s).ne'
  have hcoef1 := (hs.const_mul (p : ℂ)).div (hz.pow 2) (pow_ne_zero _ hzc)
  have hcoef0 := hs.div (hz.pow 3) (pow_ne_zero _ hzc)
  convert! (hcoef1.mul hD).sub (hcoef0.mul hK) using 1
  simp only [inverseWatsonSecond, Complex.ofRealCLM_apply, Function.comp_apply,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Pi.pow_apply, Pi.div_apply, Pi.mul_apply]
  field_simp
  ring

theorem inverseWatson_nAtive_uniform_bounds (ν : ℂ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    ‖BesselTransform.K (2 * ν) (p * inverseWatsonRoot s)‖ ≤
        watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) ∧
    ‖BesselConnection.firstDerivative (2 * ν) (p * inverseWatsonRoot s)‖ ≤
        watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) ∧
    ‖BesselConnection.secondDerivative (2 * ν) (p * inverseWatsonRoot s)‖ ≤
        watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) := by
  have h := nAtiveK_cosh_uniform_bounds (2 * ν) hp le_rfl (Real.arsinh s)
  rw [Real.cosh_arsinh] at h
  have he : Real.exp (-(p / 2) * inverseWatsonRoot s) ≤ Real.exp (-(p / 2) * |s|) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (inverseWatsonRoot_ge_abs s) hp.le]
  have hB : 0 ≤ watsonBoundConstant (2 * ν) p := (watsonBoundConstant_pos _ hp).le
  have hh := mul_le_mul_of_nonneg_left he hB
  exact ⟨h.1.trans hh, h.2.1.trans hh, h.2.2.trans hh⟩

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/InverseWatsonBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

lemma inverseWatson_coefficient_bounds {p s : ℝ} (hp : 0 < p) :
    ‖(p : ℂ) * (s : ℂ) / (inverseWatsonRoot s : ℂ) ^ 2‖ ≤ p ∧
    ‖(s : ℂ) / (inverseWatsonRoot s : ℂ) ^ 3‖ ≤ 1 ∧
    ‖(p : ℂ) ^ 2 * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 3‖ ≤ p ^ 2 ∧
    ‖(p : ℂ) / (inverseWatsonRoot s : ℂ) ^ 2 -
      3 * (p : ℂ) * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 4‖ ≤ 4 * p ∧
    ‖3 * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 5 -
      1 / (inverseWatsonRoot s : ℂ) ^ 3‖ ≤ 4 := by
  let z := inverseWatsonRoot s
  have hz : 0 < z := inverseWatsonRoot_pos s
  have hz1 : 1 ≤ z := inverseWatsonRoot_ge_one s
  have hs : |s| ≤ z := inverseWatsonRoot_ge_abs s
  have hzpow (j : ℕ) : 1 ≤ z ^ j := one_le_pow₀ hz1
  have hs1 (j : ℕ) (hj : 1 ≤ j) : |s| ≤ z ^ j := by
    apply hs.trans
    simpa only [pow_one] using pow_le_pow_right₀ hz1 hj
  have hs2 (j : ℕ) (hj : 2 ≤ j) : |s| ^ 2 ≤ z ^ j :=
    (pow_le_pow_left₀ (abs_nonneg s) hs 2).trans (pow_le_pow_right₀ hz1 hj)
  have hi (j : ℕ) : 1 / z ^ j ≤ 1 := (div_le_one (pow_pos hz j)).mpr (hzpow j)
  have hdiv1 (j : ℕ) (hj : 1 ≤ j) : |s| / z ^ j ≤ 1 := (div_le_one (pow_pos hz j)).mpr (hs1 j hj)
  have hdiv2 (j : ℕ) (hj : 2 ≤ j) : |s| ^ 2 / z ^ j ≤ 1 := (div_le_one (pow_pos hz j)).mpr (hs2 j hj)
  have h0 : ‖(p : ℂ) * (s : ℂ) / (z : ℂ) ^ 2‖ ≤ p := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, abs_of_pos hz]
    simpa only [mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left (hdiv1 2 (by omega)) hp.le
  have h1 : ‖(s : ℂ) / (z : ℂ) ^ 3‖ ≤ 1 := by
    simpa only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz] using hdiv1 3 (by omega)
  have h2 : ‖(p : ℂ) ^ 2 * (s : ℂ) ^ 2 / (z : ℂ) ^ 3‖ ≤ p ^ 2 := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, abs_of_pos hz]
    simpa only [mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left (hdiv2 3 (by omega)) (sq_nonneg p)
  have h3a : ‖(p : ℂ) / (z : ℂ) ^ 2‖ ≤ p := by
    simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hz]
    exact (div_le_self hp.le (hzpow 2))
  have h3b : ‖3 * (p : ℂ) * (s : ℂ) ^ 2 / (z : ℂ) ^ 4‖ ≤ 3 * p := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, abs_of_pos hz]
    norm_num only [show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num]
    simpa only [mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left (hdiv2 4 (by omega))
      (show 0 ≤ 3 * p by positivity)
  have h4a : ‖3 * (s : ℂ) ^ 2 / (z : ℂ) ^ 5‖ ≤ 3 := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
    norm_num only [show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num]
    simpa only [mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left (hdiv2 5 (by omega))
      (by norm_num : (0 : ℝ) ≤ 3)
  have h4b : ‖1 / (z : ℂ) ^ 3‖ ≤ 1 := by
    simpa only [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz] using hi 3
  refine ⟨h0, h1, h2, ?_, ?_⟩
  · exact (norm_sub_le _ _).trans (by linarith [h3a, h3b])
  · exact (norm_sub_le _ _).trans (by linarith [h4a, h4b])

theorem inverseWatson_jet_norm_bounds (ν : ℂ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    ‖inverseWatsonKernel ν p s‖ ≤ watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) ∧
    ‖inverseWatsonFirst ν p s‖ ≤ (p + 1) * watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) ∧
    ‖inverseWatsonSecond ν p s‖ ≤ (p ^ 2 + 4 * p + 4) *
      watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) := by
  obtain ⟨hK, hD, hDD⟩ := inverseWatson_nAtive_uniform_bounds ν hp s
  obtain ⟨h0, h1, h2, h3, h4⟩ := inverseWatson_coefficient_bounds (s := s) hp
  have hz1 := inverseWatsonRoot_ge_one s
  have hz0 := inverseWatsonRoot_pos s
  have hB : 0 ≤ watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) :=
    mul_nonneg (watsonBoundConstant_pos _ hp).le (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_⟩
  · rw [inverseWatsonKernel, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]
    exact (div_le_self (norm_nonneg _) hz1).trans hK
  · unfold inverseWatsonFirst
    calc
      _ ≤ ‖(p : ℂ) * (s : ℂ) / (inverseWatsonRoot s : ℂ) ^ 2 *
            BesselConnection.firstDerivative (2 * ν) (p * inverseWatsonRoot s)‖ +
          ‖(s : ℂ) / (inverseWatsonRoot s : ℂ) ^ 3 *
            BesselTransform.K (2 * ν) (p * inverseWatsonRoot s)‖ := norm_sub_le _ _
      _ ≤ p * (watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|)) +
          1 * (watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|)) := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul h0 hD (norm_nonneg _) hp.le)
          (mul_le_mul h1 hK (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  · unfold inverseWatsonSecond
    calc
      _ ≤ ‖((p : ℂ) ^ 2 * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 3) *
            BesselConnection.secondDerivative (2 * ν) (p * inverseWatsonRoot s)‖ +
          ‖((p : ℂ) / (inverseWatsonRoot s : ℂ) ^ 2 -
            3 * (p : ℂ) * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 4) *
              BesselConnection.firstDerivative (2 * ν) (p * inverseWatsonRoot s)‖ +
          ‖(3 * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 5 -
            1 / (inverseWatsonRoot s : ℂ) ^ 3) * BesselTransform.K (2 * ν) (p * inverseWatsonRoot s)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ p ^ 2 * (watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|)) +
          (4 * p) * (watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|)) +
          4 * (watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|)) := by
        simp only [norm_mul]
        exact add_le_add (add_le_add (mul_le_mul h2 hDD (norm_nonneg _) (sq_nonneg p))
          (mul_le_mul h3 hD (norm_nonneg _) (by positivity)))
          (mul_le_mul h4 hK (norm_nonneg _) (by norm_num))
      _ = _ := by ring

theorem inverseWatson_jet_integrable (ν : ℂ) {p : ℝ} (hp : 0 < p) :
    Integrable (inverseWatsonKernel ν p) ∧ Integrable (inverseWatsonFirst ν p) ∧
      Integrable (inverseWatsonSecond ν p) := by
  have hroot : Continuous inverseWatsonRoot := by unfold inverseWatsonRoot; fun_prop
  have hK := ((continuous_K_cosh (2 * ν) hp).comp Real.continuous_arsinh).measurable
  have hD := ((continuous_KFirst_cosh (2 * ν) hp).comp Real.continuous_arsinh).measurable
  have hDD := ((continuous_KSecond_cosh (2 * ν) hp).comp Real.continuous_arsinh).measurable
  simp only [Function.comp_def, Real.cosh_arsinh] at hK hD hDD
  have hi := integrable_exp_neg_abs (half_pos hp)
  refine ⟨(hi.const_mul (watsonBoundConstant (2 * ν) p)).mono' ?_
      (Eventually.of_forall (fun s => (inverseWatson_jet_norm_bounds ν hp s).1)),
    (hi.const_mul ((p + 1) * watsonBoundConstant (2 * ν) p)).mono' ?_
      (Eventually.of_forall (fun s => (inverseWatson_jet_norm_bounds ν hp s).2.1)),
    (hi.const_mul ((p ^ 2 + 4 * p + 4) * watsonBoundConstant (2 * ν) p)).mono' ?_
      (Eventually.of_forall (fun s => (inverseWatson_jet_norm_bounds ν hp s).2.2))⟩
  all_goals
    apply Measurable.aestronglyMeasurable
    first | unfold inverseWatsonKernel | unfold inverseWatsonFirst | unfold inverseWatsonSecond
    unfold inverseWatsonRoot
    fun_prop

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/InverseWatson.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

def watsonLeftArgument (p d : ℝ) : ℝ := (Real.sqrt (p ^ 2 + d ^ 2) + d) / 2
def watsonRightArgument (p d : ℝ) : ℝ := (Real.sqrt (p ^ 2 + d ^ 2) - d) / 2

lemma watson_product_arguments {p : ℝ} (hp : 0 < p) (d : ℝ) :
    0 < watsonLeftArgument p d ∧ 0 < watsonRightArgument p d ∧
      2 * Real.sqrt (watsonLeftArgument p d * watsonRightArgument p d) = p ∧
      watsonLeftArgument p d - watsonRightArgument p d = d := by
  have hsq := Real.sq_sqrt (show 0 ≤ p ^ 2 + d ^ 2 by positivity)
  have hr := Real.sqrt_nonneg (p ^ 2 + d ^ 2)
  have habs : |d| < Real.sqrt (p ^ 2 + d ^ 2) := by
    nlinarith [sq_abs d, abs_nonneg d, sq_pos_of_pos hp]
  have hL : 0 < watsonLeftArgument p d := by
    unfold watsonLeftArgument
    linarith [neg_abs_le d]
  have hR : 0 < watsonRightArgument p d := by
    unfold watsonRightArgument
    linarith [le_abs_self d]
  have hprod : watsonLeftArgument p d * watsonRightArgument p d = p ^ 2 / 4 := by
    unfold watsonLeftArgument watsonRightArgument
    nlinarith
  refine ⟨hL, hR, ?_, ?_⟩
  · rw [hprod, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp.le]
    norm_num <;> ring
  · unfold watsonLeftArgument watsonRightArgument
    ring

theorem integral_inverseWatsonKernel_phase (ν : ℂ) {p : ℝ} (hp : 0 < p) (d : ℝ) :
    (∫ s : ℝ, inverseWatsonKernel ν p s * Complex.exp (Complex.I * ((d * s : ℝ) : ℂ))) =
      BesselTransform.K ν (watsonLeftArgument p d) * BesselTransform.K ν (watsonRightArgument p d) := by
  obtain ⟨hL, hR, hprod, hdiff⟩ := watson_product_arguments hp d
  rw [← integral_watsonProductKernel ν hL hR,
    ← integral_comp_sinh (fun s : ℝ => inverseWatsonKernel ν p s *
      Complex.exp (Complex.I * ((d * s : ℝ) : ℂ)))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [inverseWatsonKernel, inverseWatsonRoot, sqrt_one_add_sinh_sq,
    watsonProductKernel, hprod, hdiff, Complex.real_smul]
  have hcu : (Real.cosh u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'
  field_simp

theorem inverseWatsonKernel_fourier (ν : ℂ) {p : ℝ} (hp : 0 < p) (w : ℝ) :
    𝓕 (inverseWatsonKernel ν p) w =
      BesselTransform.K ν (watsonLeftArgument p (-2 * Real.pi * w)) *
        BesselTransform.K ν (watsonRightArgument p (-2 * Real.pi * w)) := by
  rw [← integral_inverseWatsonKernel_phase ν hp]
  rw [Real.fourier_eq']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have he : (((-2 * Real.pi * (w * s) : ℝ) : ℂ) * Complex.I) =
      Complex.I * (((-2 * Real.pi * w) * s : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  exact mul_comm _ _

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/DIWatsonCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

def diLogShift (p : ℝ × ℝ) : ℝ :=
  p.1 / 2 + Real.log (4 * Real.pi) + Real.log (Real.cosh p.2)

lemma exp_half_sum (R Z : ℝ) :
    Real.exp ((R + Z) / 2) = Real.sqrt (Real.exp R * Real.exp Z) := by
  have hs : Real.exp ((R + Z) / 2) ^ 2 = Real.exp R * Real.exp Z := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  nlinarith [Real.exp_pos ((R + Z) / 2), Real.sqrt_nonneg (Real.exp R * Real.exp Z),
    Real.sq_sqrt (mul_pos (Real.exp_pos R) (Real.exp_pos Z)).le]

lemma exp_diLogShift (R u Z : ℝ) :
    Real.exp (Z / 2 + diLogShift (R, u)) =
      4 * Real.pi * Real.sqrt (Real.exp R * Real.exp Z) * Real.cosh u := by
  rw [show Z / 2 + diLogShift (R, u) =
      (R + Z) / 2 + Real.log (4 * Real.pi) + Real.log (Real.cosh u) by
    unfold diLogShift; dsimp; ring,
    Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
    Real.exp_log (Real.cosh_pos u), exp_half_sum]
  ring

theorem integrable_probe_exp {g : ℝ → ℂ} (hg : Continuous g) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) : Integrable (fun R : ℝ => g (Real.exp R)) := by
  apply (hg.comp Real.continuous_exp).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro R hR
  obtain ⟨hlR, hRU⟩ := hcut (Real.exp R) hR
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log hl hlR
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos R) hRU

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KAddition.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

private theorem pkd12e37_integral_fourier_product {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) (hFg : Integrable (𝓕 g)) (hgc : Continuous g) :
    (∫ w : ℝ, 𝓕 f w * 𝓕 g w) = ∫ u : ℝ, f u * g (-u) := by
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext u v
    simp only [LinearMap.flip_apply, innerₗ_apply_apply, real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar (by fun_prop) hf hFg
  rw [hflip] at h
  change (∫ w : ℝ, 𝓕 f w * 𝓕 g w) = ∫ u : ℝ, f u * 𝓕 (𝓕 g) u at h
  rw [h]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  have hinv := hg.fourierInv_fourier_eq hFg (hgc.continuousAt (x := -u))
  rw [Real.fourierInv_eq_fourier_neg, neg_neg] at hinv
  rw [hinv]

def kAdditionRadius (x y θ : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos (2 * θ))

lemma kAdditionRadius_square_form (x y θ : ℝ) :
    ((x + y) * Real.cos θ) ^ 2 + ((x - y) * Real.sin θ) ^ 2 =
      x ^ 2 + y ^ 2 + 2 * x * y * Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  linear_combination (x - y) ^ 2 * Real.sin_sq_add_cos_sq θ

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KAdditionKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

theorem norm_weightedImaginaryK_product_le {x y θ α δ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hδ : 0 ≤ δ) (hδpi : δ < Real.pi / 2) (hθα : |θ| ≤ α) (hαδ : α < δ) (t : ℝ) :
    ‖weightedImaginaryK x θ t * weightedImaginaryK y θ t‖ ≤
      (SpectralKernel.K 0 (x * Real.cos δ) * SpectralKernel.K 0 (y * Real.cos δ)) *
        Real.exp (-(2 * (δ - α)) * |t|) := by
  have hθδ := hθα.trans_lt hαδ
  have hxC := BesselTransform.realK_nonneg 0 (x * Real.cos δ)
  have hyC := BesselTransform.realK_nonneg 0 (y * Real.cos δ)
  rw [norm_mul]
  calc
    _ ≤ (SpectralKernel.K 0 (x * Real.cos δ) * Real.exp (-(δ - |θ|) * |t|)) *
        (SpectralKernel.K 0 (y * Real.cos δ) * Real.exp (-(δ - |θ|) * |t|)) :=
      mul_le_mul (norm_weightedImaginaryK_le hx hδ hδpi hθδ t)
        (norm_weightedImaginaryK_le hy hδ hδpi hθδ t) (norm_nonneg _) (by positivity)
    _ = (SpectralKernel.K 0 (x * Real.cos δ) * SpectralKernel.K 0 (y * Real.cos δ)) *
        Real.exp (-(2 * (δ - |θ|)) * |t|) := by
      rw [mul_mul_mul_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hxC hyC)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hθα (abs_nonneg t)]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KOneMass.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def kOneMass (r : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-Real.sqrt (r ^ 2 + s ^ 2))

lemma kOneMass_integrand_bound (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖Real.exp (-Real.sqrt (r ^ 2 + s ^ 2))‖ ≤ Real.exp (-s) := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hsq := Real.sq_sqrt (show 0 ≤ r ^ 2 + s ^ 2 by positivity)
  have hnon := Real.sqrt_nonneg (r ^ 2 + s ^ 2)
  nlinarith [sq_nonneg r]

theorem kOneMass_integrable (r : ℝ) :
    IntegrableOn (fun s => Real.exp (-Real.sqrt (r ^ 2 + s ^ 2))) (Ioi (0 : ℝ)) := by
  apply (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact kOneMass_integrand_bound r hs.le

theorem kOneMass_le_one (r : ℝ) : kOneMass r ≤ 1 := by
  rw [kOneMass, ← integral_exp_neg_Ioi_zero]
  apply integral_mono_ae (kOneMass_integrable r) (integrableOn_exp_neg_Ioi 0)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    kOneMass_integrand_bound r hs.le

theorem kOneMass_eq_mul_K_one {r : ℝ} (hr : 0 < r) :
    kOneMass r = r * SpectralKernel.K 1 r := by
  have him : (fun u : ℝ => r * Real.sinh u) '' Ioi 0 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mul_pos hr (Real.sinh_pos_iff.mpr hu)
    · intro hs
      refine ⟨Real.arsinh (s / r), Real.arsinh_pos_iff.mpr (div_pos hs hr), ?_⟩
      dsimp only
      rw [Real.sinh_arsinh]
      field_simp
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun u _ => ((Real.hasDerivAt_sinh u).const_mul r).hasDerivWithinAt)
    (fun u _ v _ huv => Real.sinh_injective (mul_left_cancel₀ hr.ne' huv))
    (fun s : ℝ => Real.exp (-Real.sqrt (r ^ 2 + s ^ 2)))
  rw [him] at h
  unfold kOneMass
  rw [h]
  have hsqrt (u : ℝ) : Real.sqrt (r ^ 2 + (r * Real.sinh u) ^ 2) = r * Real.cosh u := by
    rw [show r ^ 2 + (r * Real.sinh u) ^ 2 = (r * Real.cosh u) ^ 2 by
      nlinarith [congrArg (fun a : ℝ => r ^ 2 * a) (Real.cosh_sq_sub_sinh_sq u)],
      Real.sqrt_sq (mul_pos hr (Real.cosh_pos u)).le]
  simp_rw [hsqrt, abs_of_pos (mul_pos hr (Real.cosh_pos _))]
  rw [SpectralKernel.K, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  unfold SpectralKernel.integrand
  simp only [one_mul, smul_eq_mul]
  ring

theorem mul_K_one_le_one {r : ℝ} (hr : 0 < r) : r * SpectralKernel.K 1 r ≤ 1 := by
  rw [← kOneMass_eq_mul_K_one hr]
  exact kOneMass_le_one r

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KLApproximation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def klRescaledDenominator (a z : ℝ) : ℝ := z ^ 2 + 1 + a * z

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignRadialFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform SpectralProbe FourierTransform
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 1800000 in
def hankelSourceTransform {Y : ℝ} (g : LogTest Y) (s : ℝ) : ℂ :=
  ∫ r : ℝ in Ioi 0, nAtiveJNat 0 (s * r) * g.physical r

set_option maxHeartbeats 1800000 in
def radialFourierPolarIntegrand {Y : ℝ} (g : LogTest Y) (ξ : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * ξ * p.1 * Real.cos p.2 : ℝ) : ℂ) * Complex.I) * g.physical p.1

set_option maxHeartbeats 1800000 in
lemma norm_radialFourierPolarIntegrand {Y : ℝ} (g : LogTest Y) (ξ : ℝ) (p : ℝ × ℝ) :
    ‖radialFourierPolarIntegrand g ξ p‖ = ‖g.physical p.1‖ := by
  simp only [radialFourierPolarIntegrand, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul,
    sub_zero, Real.exp_zero, one_mul]

set_option maxHeartbeats 1800000 in
lemma integrable_radialFourierPolarIntegrand {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ξ : ℝ) :
    IntegrableOn (radialFourierPolarIntegrand g ξ)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hg : IntegrableOn g.physical (Ioi 0) :=
    ((logTest_physical_contDiff g hY).continuous.integrable_of_hasCompactSupport
      (logTest_physical_hasCompactSupport g hY)).integrableOn
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
    integrableOn_const (by simp)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hc : Continuous (radialFourierPolarIntegrand g ξ) := by
    unfold radialFourierPolarIntegrand
    have hcont := (logTest_physical_contDiff g hY).continuous
    fun_prop
  apply (hg.norm.mul_prod hi).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  simp only [norm_radialFourierPolarIntegrand, mul_one, le_refl]

set_option maxHeartbeats 1800000 in
lemma radialFourierPolarIntegrand_inner_integral {Y : ℝ} (g : LogTest Y) (ξ r : ℝ) :
    (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, radialFourierPolarIntegrand g ξ (r, θ)) =
      ((2 * Real.pi : ℝ) : ℂ) * nAtiveJNat 0 ((2 * Real.pi * ξ * r : ℝ) : ℂ) * g.physical r := by
  unfold radialFourierPolarIntegrand
  simp only [Prod.fst, Prod.snd]
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have he : (fun θ : ℝ => Complex.exp (((-2 * Real.pi * ξ * r * Real.cos θ : ℝ) : ℂ) * Complex.I)) =
      fun θ : ℝ => Complex.exp ((((-2 * Real.pi * ξ * r : ℝ) : ℂ) * (Real.cos θ : ℂ)) * Complex.I) := by
    funext θ
    push_cast
    rfl
  rw [he, integral_exp_cos_eq_nAtiveJNat_zero]
  have hn : (((-2 * Real.pi * ξ * r : ℝ) : ℂ)) = -(((2 * Real.pi * ξ * r : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hn, nAtiveJNat_neg]
  simp only [pow_zero, one_mul]
  push_cast
  rfl

set_option maxHeartbeats 1800000 in
theorem radialHankelSchwartz_fourier_real {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ξ : ℝ) :
    (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) ξ =
      ((2 * Real.pi : ℝ) : ℂ) * hankelSourceTransform g (2 * Real.pi * ξ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← Complex.integral_comp_polarCoord_symm]
  trans ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    radialFourierPolarIntegrand g ξ p
  · apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hrC : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    dsimp only
    rw [radialHankelSchwartz_apply, Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hinner : inner ℝ (Complex.polarCoord.symm p) (ξ : ℂ) = ξ * p.1 * Real.cos p.2 := by
      simp only [Complex.inner, Complex.polarCoord_symm_apply, map_mul, map_add,
        Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, sub_zero, add_zero, Complex.neg_re, Complex.I_re]
      ring
    rw [hinner]
    simp only [Algebra.smul_def, radialFourierPolarIntegrand, Algebra.algebraMap_self_apply]
    change (p.1 : ℂ) * (Complex.exp _ * (g.physical p.1 / (p.1 : ℂ))) = _
    field_simp
    <;> ring
  · have hi := integrable_radialFourierPolarIntegrand g hY ξ
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [setIntegral_prod _ hi]
    simp_rw [radialFourierPolarIntegrand_inner_integral]
    rw [hankelSourceTransform, ← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

set_option maxHeartbeats 1800000 in
theorem radialHankelSchwartz_fourier_norm {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ξ : ℂ) :
    (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) ξ =
      (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) (‖ξ‖ : ℝ) := by
  by_cases hξ : ξ = 0
  · simp only [hξ, norm_zero, Complex.ofReal_zero]
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  let c : Circle := ⟨ξ / (‖ξ‖ : ℂ), by
    simp [Submonoid.unitSphere, norm_div, Complex.norm_of_nonneg (norm_nonneg ξ), hnorm]⟩
  let A : ℂ ≃ₗᵢ[ℝ] ℂ := rotation c
  have hA : A (‖ξ‖ : ℂ) = ξ := by
    change (ξ / (‖ξ‖ : ℂ)) * (‖ξ‖ : ℂ) = ξ
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm)
  have he : (radialHankelSchwartz g hY : ℂ → ℂ) ∘ A = (radialHankelSchwartz g hY : ℂ → ℂ) := by
    funext z
    simp only [Function.comp_apply, radialHankelSchwartz_apply, A.norm_map]
  have hh := Real.fourier_comp_linearIsometry A (radialHankelSchwartz g hY : ℂ → ℂ) (‖ξ‖ : ℂ)
  rw [he, hA] at hh
  exact hh.symm

set_option maxHeartbeats 1800000 in
theorem radialHankelSchwartz_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ξ : ℂ) :
    (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) ξ =
      ((2 * Real.pi : ℝ) : ℂ) * hankelSourceTransform g (2 * Real.pi * ‖ξ‖) := by
  rw [radialHankelSchwartz_fourier_norm, radialHankelSchwartz_fourier_real]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/DoubleHeight/WatsonGeometricCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped Topology

def rationalDifference (c r : ℝ) : ℝ := r - c / r

lemma hasDerivAt_rationalDifference {c r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (rationalDifference c) (1 + c / r ^ 2) r := by
  have hd := (hasDerivAt_id r).sub ((hasDerivAt_const r c).div (hasDerivAt_id r) hr)
  convert hd using 1
  · funext x
    rfl
  · dsimp only [id_eq]
    ring

lemma rationalDifference_injOn {c : ℝ} (hc : 0 < c) : InjOn (rationalDifference c) (Ioi 0) := by
  intro a ha b hb he
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have he' : (a - b) * (a * b + c) = 0 := by
    dsimp only [rationalDifference] at he
    field_simp [ha0, hb0] at he
    nlinarith
  have hpos : 0 < a * b + c := add_pos (mul_pos ha hb) hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right (ne_of_gt hpos))

lemma rationalDifference_image {c : ℝ} (hc : 0 < c) : rationalDifference c '' Ioi 0 = univ := by
  apply Set.eq_univ_of_forall
  intro d
  obtain ⟨ha, hb, hprod, hdiff⟩ := watson_product_arguments
    (by positivity : 0 < 2 * Real.sqrt c) d
  let a := watsonLeftArgument (2 * Real.sqrt c) d
  let b := watsonRightArgument (2 * Real.sqrt c) d
  have hab : a * b = c := by
    have hs := congrArg (fun t : ℝ => t ^ 2) hprod
    nlinarith [Real.sq_sqrt (mul_pos ha hb).le, Real.sq_sqrt hc.le]
  refine ⟨a, ha, ?_⟩
  change a - c / a = d
  rw [← hab, mul_div_cancel_left₀ b (ne_of_gt ha)]
  exact hdiff

theorem integral_rationalDifference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {c : ℝ} (hc : 0 < c) :
    (∫ r in Ioi (0 : ℝ), (1 + c / r ^ 2) • f (rationalDifference c r)) = ∫ d : ℝ, f d := by
  have hi := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r hr => (hasDerivAt_rationalDifference (ne_of_gt hr)).hasDerivWithinAt)
    (rationalDifference_injOn hc) f
  rw [rationalDifference_image hc, setIntegral_univ] at hi
  symm
  convert hi using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [abs_of_pos (by positivity : 0 < 1 + c / r ^ 2)]

theorem integral_scaled_rationalDifference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    (∫ r in Ioi (0 : ℝ), (K * (1 + c / r ^ 2)) • f (K * rationalDifference c r)) =
      ∫ d : ℝ, f d := by
  simp_rw [mul_smul]
  rw [integral_smul, integral_rationalDifference (fun d => f (K * d)) hc,
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hK), smul_smul,
    mul_inv_cancel₀ hK.ne', one_smul]

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/KuznetsovRadial/SameSignPhysicalDensity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform SpectralProbe
open scoped Topology ContDiff


set_option maxHeartbeats 400000 in
def physicalSourceDensity {Y : ℝ} (g : LogTest Y) (x : ℝ) : ℂ := g.physical x / (x : ℂ)

set_option maxHeartbeats 400000 in
lemma physicalSourceDensity_support_positive {Y : ℝ} (g : LogTest Y) {x : ℝ}
    (hx : physicalSourceDensity g x ≠ 0) : 0 < x := by
  by_contra hh
  exact hx (by simp only [physicalSourceDensity, LogTest.physical, ite_eq_right hh, zero_div])

set_option maxHeartbeats 400000 in
theorem physicalSourceDensity_contDiff {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    ContDiff ℝ ∞ (physicalSourceDensity g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hl : 0 < Real.exp (-10) / Y := div_pos (Real.exp_pos _) hY
    have he : physicalSourceDensity g =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hl)] with y hy
      have hg : g.physical y = 0 := by
        by_contra hh
        exact not_le_of_gt hy (logTest_physical_support g hY hh).1
      simp only [physicalSourceDensity, hg, zero_div, Pi.zero_apply]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hf := (logTest_physical_contDiff g hY).contDiffAt (x := x)
    have hd : ContDiffAt ℝ ∞ (fun y : ℝ => (y : ℂ)) x := Complex.ofRealCLM.contDiff.contDiffAt
    convert! hf.mul (hd.inv (Complex.ofReal_ne_zero.mpr hx)) using 1
      <;> simp only [physicalSourceDensity, div_eq_mul_inv, Pi.inv_apply]

set_option maxHeartbeats 400000 in
theorem physicalSourceDensity_hasCompactSupport {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    HasCompactSupport (physicalSourceDensity g) := by
  apply HasCompactSupport.of_support_subset_isCompact (logTest_physical_hasCompactSupport g hY)
  intro x hx
  apply subset_tsupport
  intro hh
  exact hx (by simp only [physicalSourceDensity, hh, zero_div])

set_option maxHeartbeats 400000 in
lemma tsupport_physicalSourceDensity_nonneg {Y : ℝ} (g : LogTest Y) {x : ℝ}
    (hx : x ∈ tsupport (physicalSourceDensity g)) : 0 ≤ x := by
  have hs : Function.support (physicalSourceDensity g) ⊆ Ici (0 : ℝ) :=
    fun y hy => (physicalSourceDensity_support_positive g hy).le
  exact closure_minimal hs isClosed_Ici hx

set_option maxHeartbeats 400000 in
def physicalSourceSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  (physicalSourceDensity_hasCompactSupport g hY).toSchwartzMap (physicalSourceDensity_contDiff g hY)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignLaplaceJ0.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


set_option maxHeartbeats 900000 in
lemma norm_cos_ofReal_le_one (y : ℝ) : ‖Complex.cos (y : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one y

set_option maxHeartbeats 900000 in
theorem integral_laplace_cos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ in Ioi 0, (Real.exp (-a * x) : ℂ) * Complex.cos (((b * x : ℝ) : ℂ))) =
      ((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  let z₁ : ℂ := -(a : ℂ) + (b : ℂ) * Complex.I
  let z₂ : ℂ := -(a : ℂ) - (b : ℂ) * Complex.I
  have hz₁ : z₁.re < 0 := by simpa only [z₁, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero] using neg_neg_of_pos ha
  have hz₂ : z₂.re < 0 := by simpa only [z₂, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero] using neg_neg_of_pos ha
  have hpair (x : ℝ) : (Real.exp (-a * x) : ℂ) * Complex.cos (((b * x : ℝ) : ℂ)) =
      (Complex.exp (z₁ * (x : ℂ)) + Complex.exp (z₂ * (x : ℂ))) / 2 := by
    have h₁ : z₁ * (x : ℂ) = (((-a * x : ℝ) : ℂ)) + (((b * x : ℝ) : ℂ)) * Complex.I := by
      dsimp only [z₁]; push_cast; ring
    have h₂ : z₂ * (x : ℂ) = (((-a * x : ℝ) : ℂ)) + -(((b * x : ℝ) : ℂ)) * Complex.I := by
      dsimp only [z₂]; push_cast; ring
    rw [h₁, h₂, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp]
    have hc := Complex.two_cos (((b * x : ℝ) : ℂ))
    linear_combination (Real.exp (-a * x) : ℂ) / 2 * hc
  simp_rw [hpair]
  change (∫ x : ℝ in Ioi 0, (Complex.exp (z₁ * (x : ℂ)) + Complex.exp (z₂ * (x : ℂ))) * (2 : ℂ)⁻¹) = _
  rw [integral_mul_const, integral_add
    (integrableOn_exp_mul_complex_Ioi hz₁ 0) (integrableOn_exp_mul_complex_Ioi hz₂ 0),
    integral_exp_mul_complex_Ioi hz₁, integral_exp_mul_complex_Ioi hz₂]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hn₁ : z₁ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz₁; exact lt_irrefl _ hz₁
  have hn₂ : z₂ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz₂; exact lt_irrefl _ hz₂
  have hden : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hdenC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
  push_cast
  field_simp [hn₁, hn₂, hdenC]
  simp only [z₁, z₂]
  ring_nf <;> simp only [Complex.I_sq] <;> ring

set_option maxHeartbeats 900000 in
def laplaceJ0Angular (a q : ℝ) (xθ : ℝ × ℝ) : ℂ :=
  (Real.exp (-a * xθ.1) : ℂ) * Complex.cos (((q * xθ.1 * Real.cos xθ.2 : ℝ) : ℂ))

set_option maxHeartbeats 900000 in
lemma integrable_laplaceJ0Angular {a : ℝ} (ha : 0 < a) (q : ℝ) :
    Integrable (laplaceJ0Angular a q)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 Real.pi))) := by
  have he := integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have hc : Continuous (laplaceJ0Angular a q) := by unfold laplaceJ0Angular; fun_prop
  have hconst : IntegrableOn (fun _θ : ℝ => (1 : ℝ)) (Ioc 0 Real.pi) := integrableOn_const (by simp)
  apply (he.mul_prod hconst).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun xθ => by
    change ‖laplaceJ0Angular a q xθ‖ ≤ Real.exp (-a * xθ.1) * 1
    rw [laplaceJ0Angular, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_cos_ofReal_le_one _))

set_option maxHeartbeats 900000 in
theorem integral_laplace_nAtiveJNat_zero {a : ℝ} (ha : 0 < a) (q : ℝ) :
    (∫ x : ℝ in Ioi 0, (Real.exp (-a * x) : ℂ) * nAtiveJNat 0 (((q * x : ℝ) : ℂ))) =
      ((1 / Real.sqrt (a ^ 2 + q ^ 2) : ℝ) : ℂ) := by
  have hj := integrable_laplaceJ0Angular ha q
  have hh := integral_integral_swap (f := fun x θ : ℝ => laplaceJ0Angular a q (x, θ)) hj
  have hleft : (∫ x : ℝ in Ioi 0, ∫ θ : ℝ in Ioc 0 Real.pi, laplaceJ0Angular a q (x, θ)) =
      (Real.pi : ℂ) * ∫ x : ℝ in Ioi 0,
        (Real.exp (-a * x) : ℂ) * nAtiveJNat 0 (((q * x : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp only [laplaceJ0Angular]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have harg (θ : ℝ) : (((q * x * Real.cos θ : ℝ) : ℂ)) = (((q * x : ℝ) : ℂ)) * (Real.cos θ : ℂ) := by push_cast; rfl
    simp_rw [harg]
    rw [integral_cos_cos_eq_nAtiveJNat_zero]
    ring
  have hright : (∫ θ : ℝ in Ioc 0 Real.pi, ∫ x : ℝ in Ioi 0, laplaceJ0Angular a q (x, θ)) =
      ((Real.pi / Real.sqrt (a ^ 2 + q ^ 2) : ℝ) : ℂ) := by
    have he (θ : ℝ) : (∫ x : ℝ in Ioi 0, laplaceJ0Angular a q (x, θ)) =
        ((a / (a ^ 2 + q ^ 2 * (Real.cos θ) ^ 2) : ℝ) : ℂ) := by
      have hh := integral_laplace_cos ha (q * Real.cos θ)
      convert hh using 1
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        dsimp only [laplaceJ0Angular]
        rw [show q * x * Real.cos θ = q * Real.cos θ * x by ring]
      · congr 2
        ring
    simp_rw [he]
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_ofReal,
      integral_angular_laplace_cos ha q]
  rw [hleft, hright] at hh
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hh]
  push_cast
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/TauCetiPort/Complex/ParametricHolomorphy.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

Adapted from TauCeti eae3d0281f10c1d28b98a69ddeecec5e0144efb2,
Analysis/Complex/ParametricIntegralHolomorphy. The source credits lean-DLMF,
DLMFMathlib/Analysis/Complex/ParametricHolomorphy.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.ComplexIntegral

noncomputable section

open Filter Function MeasureTheory Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem hasDerivAt_integral_of_dominated_of_differentiableOn {F : ℂ → α → E} {U : Set ℂ}
    {w₀ : ℂ} {bound : α → ℝ} (hU : IsOpen U) (hw₀ : w₀ ∈ U)
    (hF_meas : ∀ w ∈ U, AEStronglyMeasurable (F w) μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ w ∈ U, ‖F w a‖ ≤ bound a) (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) U) :
    HasDerivAt (fun w ↦ ∫ a, F w a ∂μ) (∫ a, deriv (F · a) w₀ ∂μ) w₀ := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
  have hr2 : 0 < r / 2 := half_pos hr

  have hsub : ∀ w ∈ ball w₀ (r / 2), closedBall w (r / 2) ⊆ U := fun w hw ζ hζ ↦ by
    rw [mem_ball] at hw
    rw [mem_closedBall] at hζ
    exact hrU (mem_ball.mpr (by linarith [dist_triangle ζ w w₀]))

  have hF'_meas : AEStronglyMeasurable (fun a ↦ deriv (F · a) w₀) μ := by
    set v : ℕ → ℂ := fun n ↦ w₀ + ((r / 2 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hpos (n : ℕ) : 0 < r / 2 / ((n : ℝ) + 1) := by positivity
    have hv (n : ℕ) : v n ∈ U := hrU <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (hpos n).le]
      exact (div_le_self hr2.le (by simp)).trans_lt (half_lt_self hr)
    have hvt : Tendsto v atTop (𝓝[≠] w₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h : Tendsto (fun n : ℕ ↦ r / 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [mul_zero, mul_one_div] using
            tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r / 2)
        have h' : Tendsto v atTop (𝓝 (w₀ + ((0 : ℝ) : ℂ))) :=
          tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp h)
        rwa [Complex.ofReal_zero, add_zero] at h'
      · exact fun heq ↦ (hpos n).ne'
          (Complex.ofReal_eq_zero.mp (add_left_cancel (heq.trans (add_zero w₀).symm)))
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a ↦ slope (F · a) w₀ (v n)) (fun n ↦ ?_) ?_
    · simp only [slope_def_module]
      exact ((hF_meas _ (hv n)).sub (hF_meas w₀ hw₀)).const_smul _
    · filter_upwards [h_diff] with a ha
      exact (hasDerivAt_iff_tendsto_slope.mp
        ((ha w₀ hw₀).differentiableAt (hU.mem_nhds hw₀)).hasDerivAt).comp hvt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hr2)
    (F' := fun w a ↦ deriv (F · a) w) (bound := fun a ↦ bound a / (r / 2))
    (eventually_of_mem (hU.mem_nhds hw₀) hF_meas)
    (bound_integrable.mono' (hF_meas w₀ hw₀) (h_bound.mono fun a ha ↦ ha w₀ hw₀))
    hF'_meas ?_ (bound_integrable.div_const _) ?_).2
  · filter_upwards [h_bound, h_diff] with a hb hd w hw
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2
      (hd.diffContOnCl_ball (hsub w hw)) fun ζ hζ ↦ hb ζ (hsub w hw (sphere_subset_closedBall hζ))
  · filter_upwards [h_diff] with a hd w hw
    exact (hd.differentiableAt (hU.mem_nhds (hsub w hw (mem_closedBall_self hr2.le)))).hasDerivAt

end
end Erdos287.TauCetiPort.ComplexIntegral
end
end

-- Source: Erdos287/KuznetsovRadial/SameSignTestHolomorphy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 1300000 in
lemma differentiableAt_besselIntegral_order_strip {Y : ℝ} (g : LogTest Y) {ν₀ : ℂ}
    (hν₀ : -(1 / 4 : ℝ) < ν₀.re) : DifferentiableAt ℂ (besselIntegral g) ν₀ := by
  let A := ‖ν₀‖ + 1
  let B := ‖(Complex.Gamma (ν₀ + 1))⁻¹‖ + 1
  let U : Set ℂ := {ν | -(1 / 4 : ℝ) < ν.re ∧ ‖ν‖ < A ∧
    ‖(Complex.Gamma (ν + 1))⁻¹‖ < B}
  have hΓ : Continuous (fun ν : ℂ => ‖(Complex.Gamma (ν + 1))⁻¹‖) := by
    simpa only [one_div, Function.comp_apply, id_eq] using
      ((Complex.differentiable_one_div_Gamma.continuous.comp (continuous_id.add_const 1)).norm)
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_and]
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hΓ continuous_const))
  have hmem : ν₀ ∈ U := ⟨hν₀, lt_add_one _, lt_add_one _⟩
  let bound : ℝ → ℝ := fun u => (2 * B * Real.exp (A * |u - Real.log 2|)) * ‖g.profile u‖
  have hbi : Integrable bound := by
    have hg := g.smooth.continuous
    have hc : Continuous bound := by dsimp [bound]; fun_prop
    exact hc.integrable_of_hasCompactSupport g.compact.norm.mul_left
  have hb : ∀ᵐ u : ℝ, ∀ ν ∈ U,
      ‖Complex.besselJ ν (Real.exp u) * g.profile u‖ ≤ bound u := by
    apply Eventually.of_forall
    intro u ν hν
    by_cases hu : g.profile u = 0
    · simp only [bound, hu, mul_zero, norm_zero, le_refl]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_nAtiveJ_log_uniform g hν.1.le hν.2.1.le hν.2.2.le hu) (norm_nonneg _)
  have hd : ∀ᵐ u : ℝ, DifferentiableOn ℂ
      (fun ν : ℂ => Complex.besselJ ν (Real.exp u) * g.profile u) U := by
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simpa only [hu, mul_zero] using
        (differentiableOn_const (0 : ℂ) : DifferentiableOn ℂ (fun _ : ℂ => (0 : ℂ)) U)
    · exact ((differentiable_nAtiveJ_order (Real.exp_pos u) (g.window u hu).2.2).mul_const _).differentiableOn
  exact (TauCetiPort.ComplexIntegral.hasDerivAt_integral_of_dominated_of_differentiableOn
    hU hmem (fun ν hν => (besselIntegral_integrable g ν).aestronglyMeasurable) hb hbi hd).differentiableAt

set_option maxHeartbeats 1300000 in
lemma differentiableAt_besselIntegral_order_lower (N : ℕ) :
    ∀ {Y : ℝ} (g : LogTest Y) (ν : ℂ), -(N : ℝ) - 1 / 4 < ν.re →
      DifferentiableAt ℂ (besselIntegral g) ν := by
  induction N with
  | zero =>
    intro Y g ν hν
    exact differentiableAt_besselIntegral_order_strip g
      (by simpa only [Nat.cast_zero, neg_zero, zero_sub] using hν)
  | succ N ih =>
    intro Y g ν hν
    have hν1 : -(N : ℝ) - 1 / 4 < (ν + 1).re := by
      change -(N : ℝ) - 1 / 4 < ν.re + 1
      push_cast at hν
      linarith
    have hν2 : -(N : ℝ) - 1 / 4 < (ν + 2).re := by
      change -(N : ℝ) - 1 / 4 < ν.re + 2
      push_cast at hν
      linarith
    have hp := (ih (inversePhysicalLogTest g) (ν + 1) hν1).comp ν
      (differentiableAt_id.add_const (1 : ℂ))
    have hm := (ih g (ν + 2) hν2).comp ν (differentiableAt_id.add_const (2 : ℂ))
    have hc : DifferentiableAt ℂ (fun z : ℂ => 2 * (z + 1)) ν := by fun_prop
    have he : besselIntegral g = fun z : ℂ => 2 * (z + 1) *
        besselIntegral (inversePhysicalLogTest g) (z + 1) - besselIntegral g (z + 2) :=
      funext (besselIntegral_order_recurrence g)
    rw [he]
    exact (hc.mul hp).sub hm

set_option maxHeartbeats 1300000 in
theorem differentiable_besselIntegral_order {Y : ℝ} (g : LogTest Y) :
    Differentiable ℂ (besselIntegral g) := by
  intro ν
  obtain ⟨N, hN⟩ := exists_nat_gt (-ν.re)
  exact differentiableAt_besselIntegral_order_lower N g ν (by linarith)

set_option maxHeartbeats 1300000 in
theorem analyticAt_besselIntegral_order {Y : ℝ} (g : LogTest Y) (ν : ℂ) :
    AnalyticAt ℂ (besselIntegral g) ν := (differentiable_besselIntegral_order g).analyticAt ν

end
end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignOrderQuotient.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform


set_option maxHeartbeats 900000 in
lemma sameSignTransform_eq_orderQuotient {Y : ℝ} (g : LogTest Y) {ν : ℂ} (hν : ν ≠ 0) :
    sameSignTransform g.physical (ν / (2 * Complex.I)) =
      (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν / 2)) *
        (besselIntegral g ν - besselIntegral g (-ν)) := by
  let t : ℂ := ν / (2 * Complex.I)
  have htwo : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have ht : t ≠ 0 := div_ne_zero hν htwo
  have hp : 2 * Complex.I * t = ν := by dsimp [t]; field_simp
  have hm : -2 * Complex.I * t = -ν := by linear_combination -hp
  have hs : (2 : ℂ) * Complex.I * Complex.sinh ((Real.pi : ℂ) * t) =
      2 * Complex.sin ((Real.pi : ℂ) * ν / 2) := by
    have ha : (Real.pi : ℂ) * ν / 2 = ((Real.pi : ℂ) * t) * Complex.I := by
      rw [← hp]
      ring
    rw [ha, Complex.sin_mul_I]
    ring
  change sameSignTransform g.physical t = _
  rw [sameSignTransform_eq_logIntegral]
  calc
    _ = ∫ u : ℝ, ((Real.pi : ℂ) / (2 * Complex.I * Complex.sinh ((Real.pi : ℂ) * t))) *
        (Complex.besselJ ν (Real.exp u) * g.profile u -
          Complex.besselJ (-ν) (Real.exp u) * g.profile u) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      dsimp only
      rw [sameSignKernel, ite_eq_right ht, hp, hm]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν / 2)) *
        (besselIntegral g ν - besselIntegral g (-ν)) := by
      rw [integral_const_mul, integral_sub (besselIntegral_integrable g _) (besselIntegral_integrable g _), hs]
      rfl

end
end Erdos287.KuznetsovRadial
end

