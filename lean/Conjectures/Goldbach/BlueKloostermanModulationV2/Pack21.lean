import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack01
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack08
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack13
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack14
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack16
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack17
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack18

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 21 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
Third-party copyright notices of the segments in this file:
  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Copyright (c) 2026 Chris Birkbeck. All rights reserved.
-/

-- Source: Erdos287/SpectralKernel/Whittaker.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set

def whittaker (r a y : ℝ) : ℝ := y ^ (1 / 2 : ℝ) * K r (a * y)

def whittakerDerivative (r a y : ℝ) : ℝ :=
  y ^ (1 / 2 : ℝ) * (K r (a * y) / (2 * y) + a * firstDerivative r (a * y))

def whittakerSecond (r a y : ℝ) : ℝ :=
  y ^ (1 / 2 : ℝ) * (-K r (a * y) / (4 * y ^ 2) +
    a * firstDerivative r (a * y) / y + a ^ 2 * secondDerivative r (a * y))

lemma whittaker_eq_sqrt (r a y : ℝ) : whittaker r a y = Real.sqrt y * K r (a * y) := by
  rw [whittaker, Real.sqrt_eq_rpow]

lemma hasDerivAt_halfPower {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => y ^ (1 / 2 : ℝ)) (y ^ (1 / 2 : ℝ) / (2 * y)) y := by
  have h := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hy.ne')
  rw [Real.rpow_sub_one hy.ne'] at h
  convert h using 1 <;> ring

theorem hasDerivAt_whittaker {r a y : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (whittaker r a) (whittakerDerivative r a y) y := by
  have hK := (hasDerivAt_K hr (mul_pos ha hy)).comp y ((hasDerivAt_id y).const_mul a)
  have h := (hasDerivAt_halfPower hy).mul hK
  change HasDerivAt (fun y => y ^ (1 / 2 : ℝ) * K r (a * y)) _ y
  convert! h using 1
  dsimp [whittakerDerivative]
  ring

theorem hasDerivAt_whittakerDerivative {r a y : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (whittakerDerivative r a) (whittakerSecond r a y) y := by
  have hK := (hasDerivAt_K hr (mul_pos ha hy)).comp y ((hasDerivAt_id y).const_mul a)
  have hD := (hasDerivAt_firstDerivative hr (mul_pos ha hy)).comp y ((hasDerivAt_id y).const_mul a)
  have hQ := hK.div ((hasDerivAt_id y).const_mul 2) (by positivity : 2 * y ≠ 0)
  have hsum := hQ.add (hD.const_mul a)
  have h := (hasDerivAt_halfPower hy).mul hsum
  change HasDerivAt (fun y => y ^ (1 / 2 : ℝ) *
    (K r (a * y) / (2 * y) + a * firstDerivative r (a * y))) _ y
  convert! h using 1
  dsimp [whittakerSecond]
  field_simp
  ring

theorem whittaker_eigen_equation {r a y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 < a) (hy : 0 < y) :
    y ^ 2 * whittakerSecond r a y +
      (1 / 4 - r ^ 2 - a ^ 2 * y ^ 2) * whittaker r a y = 0 := by
  have heq : y ^ 2 * whittakerSecond r a y +
      (1 / 4 - r ^ 2 - a ^ 2 * y ^ 2) * whittaker r a y =
      y ^ (1 / 2 : ℝ) * ((a * y) ^ 2 * secondDerivative r (a * y) +
        (a * y) * firstDerivative r (a * y) - ((a * y) ^ 2 + r ^ 2) * K r (a * y)) := by
    dsimp [whittakerSecond, whittaker]
    field_simp
    ring
  rw [heq, K_bessel_equation hr hr' (mul_pos ha hy), mul_zero]

theorem whittaker_pos (r : ℝ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) : 0 < whittaker r a y :=
  mul_pos (Real.rpow_pos_of_pos hy _) (K_pos r (mul_pos ha hy))

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralKernel/WhittakerTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open Filter Set
open scoped Topology

theorem whittaker_exponential_upper (r : ℝ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hay : 1 ≤ a * y) :
    |whittaker r a y| ≤ y ^ (1 / 2 : ℝ) * K r (1 / 2) * Real.exp (-a * y / 2) := by
  rw [abs_of_pos (whittaker_pos r ha hy)]
  have hh := mul_le_mul_of_nonneg_left (K_exponential_upper r hay) (Real.rpow_nonneg hy.le (1 / 2 : ℝ))
  simpa only [whittaker, mul_assoc, mul_comm (Real.exp _), neg_mul] using hh

theorem whittakerDerivative_exponential_upper {r a y : ℝ} (hr : 0 ≤ r)
    (ha : 0 < a) (hy : 1 ≤ y) (hay : 1 ≤ a * y) :
    |whittakerDerivative r a y| ≤ y ^ (1 / 2 : ℝ) *
      (K r (1 / 2) + a * K (r + 1) (1 / 2)) * Real.exp (-a * y / 2) := by
  have hy0 : 0 < y := by linarith
  have hK := K_exponential_upper r hay
  have hD := firstDerivative_exponential_upper hr hay
  have hd := mul_le_mul_of_nonneg_left hD ha.le
  have hdiv : K r (a * y) / (2 * y) ≤ K r (a * y) :=
    div_le_self (K_pos r (mul_pos ha hy0)).le (by linarith)
  have hinner : |K r (a * y) / (2 * y) + a * firstDerivative r (a * y)| ≤
      (K r (1 / 2) + a * K (r + 1) (1 / 2)) * Real.exp (-(a * y) / 2) := by
    calc
      _ ≤ |K r (a * y) / (2 * y)| + |a * firstDerivative r (a * y)| := abs_add_le _ _
      _ = K r (a * y) / (2 * y) + a * |firstDerivative r (a * y)| := by
        rw [abs_of_pos (div_pos (K_pos r (mul_pos ha hy0)) (by positivity)), abs_mul, abs_of_pos ha]
      _ ≤ _ := by nlinarith only [hdiv, hK, hd]
  rw [whittakerDerivative, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
  simpa only [mul_assoc, neg_mul] using mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hy0.le _)

theorem tendsto_rpow_mul_whittaker (r p : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y ^ p * whittaker r a y) atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 1 / 2) (a / 2)
    (by positivity)).mul_const (K r (1 / 2))
  have hm : Tendsto (fun y : ℝ => y ^ (p + 1 / 2) * K r (1 / 2) * Real.exp (-a * y / 2))
      atTop (𝓝 0) := by
    convert! hlim using 1
    · funext y
      rw [show -(a / 2) * y = -a * y / 2 by ring]
      ring
    · simp
  apply squeeze_zero_norm' ?_ hm
  have hlarge : ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧ 1 ≤ a * y := by
    filter_upwards [eventually_ge_atTop (max 1 (1 / a))] with y hy
    refine ⟨(le_max_left _ _).trans hy, ?_⟩
    simpa only [mul_comm] using (div_le_iff₀ ha).mp ((le_max_right _ _).trans hy)
  filter_upwards [hlarge] with y hy
  have hy0 : 0 < y := by linarith [hy.1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
  have hh := mul_le_mul_of_nonneg_left (whittaker_exponential_upper r ha hy0 hy.2)
    (Real.rpow_nonneg hy0.le p)
  rw [Real.rpow_add hy0]
  convert hh using 1 <;> ring

theorem tendsto_rpow_mul_whittakerDerivative {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (p : ℝ) :
    Tendsto (fun y : ℝ => y ^ p * whittakerDerivative r a y) atTop (𝓝 0) := by
  let C := K r (1 / 2) + a * K (r + 1) (1 / 2)
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 1 / 2) (a / 2)
    (by positivity)).mul_const C
  have hm : Tendsto (fun y : ℝ => y ^ (p + 1 / 2) * C * Real.exp (-a * y / 2))
      atTop (𝓝 0) := by
    convert! hlim using 1
    · funext y
      rw [show -(a / 2) * y = -a * y / 2 by ring]
      ring
    · simp
  apply squeeze_zero_norm' ?_ hm
  have hlarge : ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧ 1 ≤ a * y := by
    filter_upwards [eventually_ge_atTop (max 1 (1 / a))] with y hy
    refine ⟨(le_max_left _ _).trans hy, ?_⟩
    simpa only [mul_comm] using (div_le_iff₀ ha).mp ((le_max_right _ _).trans hy)
  filter_upwards [hlarge] with y hy
  have hy0 : 0 < y := by linarith [hy.1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
  have hh := mul_le_mul_of_nonneg_left (whittakerDerivative_exponential_upper hr ha hy.1 hy.2)
    (Real.rpow_nonneg hy0.le p)
  rw [Real.rpow_add hy0]
  convert hh using 1 <;> ring

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/MaassPoincare/ZeroMode/Classification.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.ZeroMode

open Set

lemma eq_initialSolution {s : ℝ} (hs : s ≠ 0) {c cp : ℝ → ℂ}
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y) y) :
    ∀ y, 0 < y → c y = initialSolution s (c 1) (cp 1) y ∧
      cp y = initialDerivative s (c 1) (cp 1) y := by
  have hV : ContinuousOn (fun y : ℝ => (((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy)))
  apply ScalarODE.eq_of_initial_data hV hc hcp
    (fun y hy => initialSolution_hasDerivAt s (c 1) (cp 1) hy)
    (fun y hy => initialDerivative_hasDerivAt s (c 1) (cp 1) hy) (by norm_num : (0 : ℝ) < 1)
  · exact (initialSolution_one s (c 1) (cp 1)).symm
  · exact (initialDerivative_one hs (c 1) (cp 1)).symm

lemma exists_power_combination {s : ℝ} (hs : s ≠ 0) {c cp : ℝ → ℂ}
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y) y) :
    ∃ A B : ℂ, ∀ y, 0 < y → c y =
      A * power (1 / 2 + s) y + B * power (1 / 2 - s) y := by
  refine ⟨initialPlus s (c 1) (cp 1), c 1 - initialPlus s (c 1) (cp 1), fun y hy => ?_⟩
  exact (eq_initialSolution hs hc hcp y hy).1

end Erdos287.MaassPoincare.ZeroMode
end
end

-- Source: Erdos287/MaassPoincare/ZeroMode/Tail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.ZeroMode

open MeasureTheory Set

lemma power_div_continuousOn (a : ℝ) :
    ContinuousOn (fun y : ℝ => power a y / (y : ℂ)) (Ici (1 : ℝ)) := by
  intro y hy
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  exact ((power_hasDerivAt a hypos).continuousAt.div
    Complex.ofRealCLM.continuous.continuousAt (Complex.ofReal_ne_zero.mpr hypos.ne')).continuousWithinAt

lemma norm_power_div_sq (a : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖power a y / (y : ℂ)‖ ^ 2 = y ^ (2 * a - 2) := by
  have hp : ‖power a y‖ = y ^ a := by
    simp only [power, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (Real.rpow_pos_of_pos hy a)
  have hd : ‖power a y / (y : ℂ)‖ = y ^ a / y := by
    have hh := norm_div (power a y) (y : ℂ)
    simpa only [hp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy] using! hh
  rw [hd, div_pow]
  have hnum : (y ^ a) ^ 2 = y ^ (2 * a) := by
    rw [pow_two, ← Real.rpow_add hy]
    congr 1
    ring
  rw [hnum, Real.rpow_sub hy, Real.rpow_two]

lemma power_div_memLp_iff (a : ℝ) :
    MemLp (fun y : ℝ => power a y / (y : ℂ)) 2 (volume.restrict (Ici (1 : ℝ))) ↔ a < 1 / 2 := by
  rw [memLp_two_iff_integrable_sq_norm
    ((power_div_continuousOn a).aestronglyMeasurable measurableSet_Ici)]
  have he : (fun y : ℝ => ‖power a y / (y : ℂ)‖ ^ 2) =ᵐ[volume.restrict (Ici (1 : ℝ))]
      (fun y : ℝ => y ^ (2 * a - 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    exact norm_power_div_sq a (lt_of_lt_of_le zero_lt_one hy)
  rw [integrable_congr he, ← restrict_Ioi_eq_restrict_Ici]
  change IntegrableOn (fun y : ℝ => y ^ (2 * a - 2)) (Ioi (1 : ℝ)) ↔ _
  rw [integrableOn_Ioi_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

lemma growing_coefficient_eq_zero {s : ℝ} (hs : 0 < s) (A B : ℂ)
    (hL2 : IntegrableOn (fun y : ℝ =>
      ‖(A * power (1 / 2 + s) y + B * power (1 / 2 - s) y) / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ))) : A = 0 := by
  have hminus : MemLp (fun y : ℝ => power (1 / 2 - s) y / (y : ℂ)) 2
      (volume.restrict (Ici (1 : ℝ))) := (power_div_memLp_iff _).mpr (by linarith)
  have hcomb : MemLp (fun y : ℝ =>
      A * (power (1 / 2 + s) y / (y : ℂ)) + B * (power (1 / 2 - s) y / (y : ℂ)))
      2 (volume.restrict (Ici (1 : ℝ))) := by
    have hc : ContinuousOn (fun y : ℝ =>
        A * (power (1 / 2 + s) y / (y : ℂ)) + B * (power (1 / 2 - s) y / (y : ℂ))) (Ici (1 : ℝ)) :=
      (continuousOn_const.mul (power_div_continuousOn _)).add
        (continuousOn_const.mul (power_div_continuousOn _))
    apply (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable measurableSet_Ici)).mpr
    apply hL2.congr
    filter_upwards [] with y
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    ring
  have hA : MemLp (fun y : ℝ => A * (power (1 / 2 + s) y / (y : ℂ))) 2
      (volume.restrict (Ici (1 : ℝ))) := by
    apply (hcomb.sub (hminus.const_mul B)).ae_eq
    filter_upwards [] with y
    change A * (power (1 / 2 + s) y / (y : ℂ)) + B * (power (1 / 2 - s) y / (y : ℂ)) -
      B * (power (1 / 2 - s) y / (y : ℂ)) = _
    ring
  by_contra hne
  have hplus : MemLp (fun y : ℝ => power (1 / 2 + s) y / (y : ℂ)) 2
      (volume.restrict (Ici (1 : ℝ))) := by
    apply (hA.const_mul A⁻¹).ae_eq
    filter_upwards [] with y
    change A⁻¹ * (A * (power (1 / 2 + s) y / (y : ℂ))) = _
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have he := (power_div_memLp_iff _).mp hplus
  linarith

end Erdos287.MaassPoincare.ZeroMode
end
end

-- Source: Erdos287/MaassPoincare/ZeroMode/Boundary.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff

namespace ZeroMode

lemma eq_decaying_power {s : ℝ} (hs : 0 < s) {c cp : ℝ → ℂ}
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y) y)
    (hL2 : IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ))) :
    ∃ ρ : ℂ, ∀ y, 0 < y → c y = ρ * power (1 / 2 - s) y := by
  obtain ⟨A, B, hAB⟩ := exists_power_combination hs.ne' hc hcp
  have hmodel : IntegrableOn (fun y : ℝ =>
      ‖(A * power (1 / 2 + s) y + B * power (1 / 2 - s) y) / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ)) := by
    apply hL2.congr
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    rw [hAB y (lt_of_lt_of_le zero_lt_one hy)]
  have hA := growing_coefficient_eq_zero hs A B hmodel
  refine ⟨B, fun y hy => ?_⟩
  rw [hAB y hy, hA, zero_mul, zero_add]

lemma exists_decaying_power_of_contDiff {s : ℝ} (hs : 0 < s) {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Ioi (0 : ℝ)))
    (hode : ∀ y, 0 < y → iteratedDeriv 2 c y =
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y))
    (hL2 : IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ))) :
    ∃ ρ : ℂ, ∀ y, 0 < y → c y = ρ * power (1 / 2 - s) y := by
  have hd : ContDiffOn ℝ 1 (deriv c) (Ioi (0 : ℝ)) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hc).2.2
  apply eq_decaying_power hs (cp := deriv c) ?_ ?_ hL2
  · intro y hy
    exact ((hc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  · intro y hy
    have hh := ((hd.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    rw [iteratedDeriv_two_eq] at hode
    rwa [hode y hy] at hh

end ZeroMode

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/ZeroMode/SmallHeight.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.ZeroMode

open MeasureTheory Set Filter
open scoped Topology

lemma power_tail_mass {a : ℝ} (ha : a < 1 / 2) (ρ : ℂ) {b : ℝ} (hb : 0 < b) :
    (∫ y in Ici b, ‖ρ * power a y / (y : ℂ)‖ ^ 2) =
      ‖ρ‖ ^ 2 * (b ^ (2 * a - 1) / (1 - 2 * a)) := by
  have heq : (fun y : ℝ => ‖ρ * power a y / (y : ℂ)‖ ^ 2) =ᵐ[volume.restrict (Ici b)]
      (fun y : ℝ => ‖ρ‖ ^ 2 * y ^ (2 * a - 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    rw [mul_div_assoc, norm_mul, mul_pow, norm_power_div_sq a (hb.trans_le hy)]
  rw [integral_congr_ae heq, integral_const_mul, ← restrict_Ioi_eq_restrict_Ici,
    integral_Ioi_rpow_of_lt (by linarith : 2 * a - 2 < -1) hb]
  congr 1
  rw [show 2 * a - 2 + 1 = 2 * a - 1 by ring]
  rw [show 2 * a - 1 = -(1 - 2 * a) by ring, div_neg, neg_div, neg_neg]

lemma coefficient_eq_zero_of_small_height_mass_bound {a : ℝ} (ha : a < 0) (ρ : ℂ)
    (C M : ℝ)
    (hbound : ∀ b, 0 < b → (∫ y in Ici b, ‖ρ * power a y / (y : ℂ)‖ ^ 2) ≤ (1 + C / b) * M) :
    ρ = 0 := by
  have hpositive : 0 < 1 - 2 * a := by linarith
  have hmul (b : ℝ) (hb : 0 < b) : ‖ρ‖ ^ 2 / (1 - 2 * a) ≤
      (b ^ (1 - 2 * a) + C * b ^ (-2 * a)) * M := by
    have hh := mul_le_mul_of_nonneg_left (hbound b hb)
      (le_of_lt (Real.rpow_pos_of_pos hb (1 - 2 * a)))
    rw [power_tail_mass (by linarith : a < 1 / 2) ρ hb] at hh
    have hleft : b ^ (1 - 2 * a) * (‖ρ‖ ^ 2 * (b ^ (2 * a - 1) / (1 - 2 * a))) =
        ‖ρ‖ ^ 2 / (1 - 2 * a) := by
      have hp : b ^ (1 - 2 * a) * b ^ (2 * a - 1) = 1 := by
        rw [← Real.rpow_add hb, show (1 - 2 * a) + (2 * a - 1) = 0 by ring, Real.rpow_zero]
      calc
        _ = ‖ρ‖ ^ 2 / (1 - 2 * a) * (b ^ (1 - 2 * a) * b ^ (2 * a - 1)) := by ring
        _ = _ := by rw [hp, mul_one]
    have hright : b ^ (1 - 2 * a) * ((1 + C / b) * M) =
        (b ^ (1 - 2 * a) + C * b ^ (-2 * a)) * M := by
      have hp : b ^ (1 - 2 * a) / b = b ^ (-2 * a) := by
        calc
          _ = b ^ (1 - 2 * a) / b ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = b ^ ((1 - 2 * a) - 1) := (Real.rpow_sub hb _ _).symm
          _ = _ := by congr 1; ring
      calc
        _ = (b ^ (1 - 2 * a) + C * (b ^ (1 - 2 * a) / b)) * M := by ring
        _ = _ := by rw [hp]
    rwa [hleft, hright] at hh
  have hp : Tendsto (fun b : ℝ => b ^ (1 - 2 * a)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const_nhds_zero hpositive)
  have hq : Tendsto (fun b : ℝ => b ^ (-2 * a)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const_nhds_zero (by linarith))
  have hlim : Tendsto (fun b : ℝ => (b ^ (1 - 2 * a) + C * b ^ (-2 * a)) * M)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_add, zero_mul] using (hp.add (hq.const_mul C)).mul_const M
  have hz : ‖ρ‖ ^ 2 / (1 - 2 * a) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (eventually_mem_nhdsWithin.mono (fun b hb => hmul b hb))
  have hn : ‖ρ‖ ^ 2 ≤ 0 := (div_le_iff₀ hpositive).mp hz |>.trans_eq (zero_mul _)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg ρ])

end Erdos287.MaassPoincare.ZeroMode
end
end

-- Source: Erdos287/MaassPoincare/ZeroMode/Threshold.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.ZeroMode

open Set MeasureTheory

noncomputable section

lemma powerDerivative_eq_div (a : ℝ) {y : ℝ} (hy : 0 < y) :
    powerDerivative a y = (((a / y : ℝ) : ℂ)) * power a y := by
  rw [powerDerivative, Real.rpow_sub_one hy.ne']
  simp only [power, Complex.ofReal_mul, Complex.ofReal_div]
  ring

def logPower (y : ℝ) : ℂ := power (1 / 2) y * (Real.log y : ℂ)

def logPowerDerivative (y : ℝ) : ℂ :=
  powerDerivative (1 / 2) y * (Real.log y : ℂ) + power (1 / 2) y / (y : ℂ)

lemma realLog_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((1 : ℂ) / (y : ℂ)) y := by
  simpa only [one_div, Complex.ofReal_inv] using! (Real.hasDerivAt_log hy.ne').ofReal_comp

end

end Erdos287.MaassPoincare.ZeroMode
end
end

-- Source: Erdos287/MaassPoincare/ZeroMode/ThresholdTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.ZeroMode

open MeasureTheory Set Filter
open scoped Topology

end Erdos287.MaassPoincare.ZeroMode
end
end

-- Source: Erdos287/MaassPoincare/ZeroMode/ThresholdBoundary.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff

namespace ZeroMode

end ZeroMode

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/ZeroMode/LogCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.ZeroMode

open MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

end

end Erdos287.MaassPoincare.ZeroMode
end
end

-- Source: Erdos287/MaassPoincare/ZeroMode/RegularProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff

namespace ZeroMode

end ZeroMode

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/ZeroMode/RegularBoundary.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/CuspInfinitySpace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

noncomputable section

def zeroModePoincareGenerators {N : ℕ} (hN : 0 < N) : Set (Lp ℂ 2 (quotientArea N)) :=
  {p | ∃ (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (b B : ℝ) (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B), p = poincareL2 hN 0 hφ.continuous hb hcut}

def cuspInfinitySpace {N : ℕ} (hN : 0 < N) : Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  (Submodule.span ℂ (zeroModePoincareGenerators hN))ᗮ

lemma cuspInfinitySpace_isClosed {N : ℕ} (hN : 0 < N) :
    IsClosed (cuspInfinitySpace hN : Set (Lp ℂ 2 (quotientArea N))) :=
  (Submodule.span ℂ (zeroModePoincareGenerators hN)).isClosed_orthogonal

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/CuspInfinityResolvent.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff

noncomputable section

instance cuspInfinitySpace_completeSpace {N : ℕ} (hN : 0 < N) :
    CompleteSpace (cuspInfinitySpace hN) := (cuspInfinitySpace_isClosed hN).completeSpace_coe

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/SpectralGap/SpectralAtoms.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare SpectralResolution

noncomputable section

lemma surfaceBorelCalculus_real_scale {N : ℕ} (hN : 0 < N)
    (f g : BoundedBorelFunction ℝ) (c : ℝ) (hfg : ∀ r, g r = c * f r)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceBorelCalculus hN g u = (c : ℂ) • surfaceBorelCalculus hN f u := by
  exact boundedBorelCalculus_real_scale _ _ _ _ c
    (fun t => hfg (operatorParameter t)) u

def atomMoment (r : ℝ) : BoundedBorelFunction ℝ where
  toFun := ({r} : Set ℝ).indicator (fun _ => r)
  measurable := measurable_const.indicator (measurableSet_singleton r)
  bound := Real.nnabs r
  norm_le t := by
    by_cases ht : t = r <;> simp [Set.indicator, ht]

lemma atomMoment_eq (r t : ℝ) :
    atomMoment r t = t * BoundedBorelFunction.indicator {r} (measurableSet_singleton r) t := by
  by_cases ht : t = r <;> simp [atomMoment, BoundedBorelFunction.indicator, Set.indicator, ht]

theorem surfaceSpectralProjection_singleton_graph {N : ℕ} (hN : 0 < N) (r : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    (surfaceSpectralProjection hN {r} (measurableSet_singleton r) u,
      (r : ℂ) • surfaceSpectralProjection hN {r} (measurableSet_singleton r) u) ∈
        (surfaceLaplacian hN).graph := by
  have hgraph := KuznetsovRadial.surface_packet_graph hN
    (.indicator {r} (measurableSet_singleton r)) (atomMoment r) (atomMoment_eq r) u
  have hmoment : surfaceBorelCalculus hN (atomMoment r) u =
      (r : ℂ) • surfaceBorelCalculus hN (.indicator {r} (measurableSet_singleton r)) u := by
    apply surfaceBorelCalculus_real_scale hN _ _ r _ u
    intro t
    by_cases ht : t = r <;> simp [atomMoment, BoundedBorelFunction.indicator, Set.indicator, ht]
  rw [hmoment] at hgraph
  exact hgraph

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/FourierUniqueness.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ContDiff ComplexConjugate

noncomputable section

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralKernel/Wronskian.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open Set

lemma whittakerSecond_eq_potential {r a y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 < a) (hy : 0 < y) :
    whittakerSecond r a y =
      (a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2) * whittaker r a y := by
  have h := whittaker_eigen_equation hr hr' ha hy
  field_simp
  nlinarith only [h]

def whittakerWronskian (r a : ℝ) (c c' : ℝ → ℂ) (y : ℝ) : ℂ :=
  c y * (whittakerDerivative r a y : ℂ) - c' y * (whittaker r a y : ℂ)

theorem hasDerivAt_whittakerWronskian {r a y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 < a) (hy : 0 < y) {c c' : ℝ → ℂ}
    (hc : HasDerivAt c (c' y) y)
    (hc' : HasDerivAt c' ((a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2 : ℝ) * c y) y) :
    HasDerivAt (whittakerWronskian r a c c') 0 y := by
  have hw := (hasDerivAt_whittaker hr ha hy).ofReal_comp
  have hwd := (hasDerivAt_whittakerDerivative hr ha hy).ofReal_comp
  have heq := whittakerSecond_eq_potential hr hr' ha hy
  convert! (hc.mul hwd).sub (hc'.mul hw) using 1
  simp only [heq, Complex.ofReal_mul]
  ring

theorem whittakerWronskian_constant {r a : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : 0 < a)
    {c c' : ℝ → ℂ} (hc : ∀ y, 0 < y → HasDerivAt c (c' y) y)
    (hc' : ∀ y, 0 < y → HasDerivAt c'
      ((a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2 : ℝ) * c y) y) :
    ∃ W : ℂ, ∀ y, 0 < y → whittakerWronskian r a c c' y = W := by
  have hd (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :=
    hasDerivAt_whittakerWronskian hr hr' ha hy (hc y hy) (hc' y hy)
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv)

theorem eq_mul_whittaker_of_wronskian_zero {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a)
    {c c' : ℝ → ℂ} (hc : ∀ y, 0 < y → HasDerivAt c (c' y) y)
    (hW : ∀ y, 0 < y → whittakerWronskian r a c c' y = 0) :
    ∃ ρ : ℂ, ∀ y, 0 < y → c y = ρ * (whittaker r a y : ℂ) := by
  have hd (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun y => c y / (whittaker r a y : ℂ)) 0 y := by
    have hne : (whittaker r a y : ℂ) ≠ 0 := by exact_mod_cast (whittaker_pos r ha hy).ne'
    have hh := (hc y hy).div (hasDerivAt_whittaker hr ha hy).ofReal_comp hne
    have hz : c' y * (whittaker r a y : ℂ) - c y * (whittakerDerivative r a y : ℂ) = 0 := by
      have hw := hW y hy
      dsimp [whittakerWronskian] at hw
      linear_combination -hw
    simpa only [hz, zero_div, Pi.div_apply] using! hh
  obtain ⟨ρ, hρ⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv)
  refine ⟨ρ, fun y hy => ?_⟩
  exact (div_eq_iff (by exact_mod_cast (whittaker_pos r ha hy).ne')).mp (hρ y hy)

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralKernel/PolynomialClassification.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open Filter Set
open scoped Topology

theorem tendsto_whittakerWronskian_of_linear_growth {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a)
    {c c' : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ y : ℝ in atTop, ‖c y‖ ≤ C * y ∧ ‖c' y‖ ≤ C * y) :
    Tendsto (whittakerWronskian r a c c') atTop (𝓝 0) := by
  have h0 : Tendsto (fun y : ℝ => y * whittaker r a y) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_whittaker r 1 ha
  have h1 : Tendsto (fun y : ℝ => y * whittakerDerivative r a y) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_whittakerDerivative hr ha 1
  have hm : Tendsto (fun y : ℝ => C * (|y * whittakerDerivative r a y| + |y * whittaker r a y|))
      atTop (𝓝 0) := by
    simpa only [abs_zero, zero_add, mul_zero] using (h1.abs.add h0.abs).const_mul C
  apply squeeze_zero_norm' ?_ hm
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with y hy hy1
  have hy0 : 0 ≤ y := by linarith
  calc
    _ ≤ ‖c y * (whittakerDerivative r a y : ℂ)‖ + ‖c' y * (whittaker r a y : ℂ)‖ := norm_sub_le _ _
    _ = ‖c y‖ * |whittakerDerivative r a y| + ‖c' y‖ * |whittaker r a y| := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (C * y) * |whittakerDerivative r a y| + (C * y) * |whittaker r a y| :=
      (add_le_add) (mul_le_mul_of_nonneg_right hy.1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _))
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hy0]; ring

theorem eq_mul_whittaker_of_linear_growth {r a : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : 0 < a)
    {c c' : ℝ → ℂ} (hc : ∀ y, 0 < y → HasDerivAt c (c' y) y)
    (hc' : ∀ y, 0 < y → HasDerivAt c'
      ((a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2 : ℝ) * c y) y)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ y : ℝ in atTop, ‖c y‖ ≤ C * y ∧ ‖c' y‖ ≤ C * y) :
    ∃ ρ : ℂ, ∀ y, 0 < y → c y = ρ * ((Real.sqrt y * K r (a * y) : ℝ) : ℂ) := by
  obtain ⟨W, hW⟩ := whittakerWronskian_constant hr hr' ha hc hc'
  have ht := tendsto_whittakerWronskian_of_linear_growth hr ha hC hbound
  have heq : whittakerWronskian r a c c' =ᶠ[atTop] fun _ => W := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact hW y hy
  have hw0 : W = 0 := tendsto_nhds_unique tendsto_const_nhds (ht.congr' heq)
  obtain ⟨ρ, hρ⟩ := eq_mul_whittaker_of_wronskian_zero hr ha hc
    (fun y hy => (hW y hy).trans hw0)
  exact ⟨ρ, fun y hy => by simpa only [whittaker_eq_sqrt] using hρ y hy⟩

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralKernel/L2Classification.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter

theorem eq_mul_K_of_weighted_square_integrable {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Ioi 0)) {r a Y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : 0 < a)
    (hODE : ∀ y, 0 < y → deriv (deriv c) y =
      ((a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y)
    (hL2 : IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici Y)) :
    ∃ ρ : ℂ, ∀ y, 0 < y → c y = ρ * ((Real.sqrt y * K r (a * y) : ℝ) : ℂ) := by
  have hdc : ContDiffOn ℝ 1 (deriv c) (Ioi 0) := hc.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hfirst (y : ℝ) (hy : 0 < y) : HasDerivAt c (deriv c y) y :=
    ((hc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  have hsecond (y : ℝ) (hy : 0 < y) : HasDerivAt (deriv c)
      (((a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y) y := by
    rw [← hODE y hy]
    exact ((hdc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨D, hD, hgrowth⟩ :=
    MaassPoincare.physical_ode_linear_growth_of_weighted_square_integrable hc hODE hL2
  apply eq_mul_whittaker_of_linear_growth hr hr' ha hfirst hsecond
    (show 0 ≤ 4 * D by positivity)
  filter_upwards [eventually_ge_atTop (max Y 1)] with y hy
  have hy1 : 1 ≤ y := (le_max_right Y 1).trans hy
  have hh := hgrowth y hy
  constructor <;> nlinarith [norm_nonneg (c y), norm_nonneg (deriv c y)]

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralKernel/SurfaceCoefficients.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set MaassPoincare

theorem surfaceEigenvector_fourier_eq_K {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    {n : ℤ} (hn : n ≠ 0) :
    ∃ ρ : ℂ, heightFourierCoefficient (surfaceL2Lift u.val) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ * (K r (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ) := by
  obtain ⟨c, hc, hca, hODE⟩ := surfaceEigenvector_fourier_exists_contDiff_two_rep hN u
    (1 / 4 - r ^ 2) heig n
  let a : ℝ := 2 * Real.pi * n.natAbs
  have ha : 0 < a := by
    have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
    dsimp [a]
    positivity
  have hfreq : (2 * Real.pi * (n : ℝ)) ^ 2 = a ^ 2 := by
    dsimp [a]
    simp only [mul_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hEq (y : ℝ) (hy : 0 < y) : deriv (deriv c) y =
      ((a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y := by
    rw [← iteratedDeriv_two_eq, hODE y hy]
    congr 2
    rw [hfreq]
    ring
  have hL2 : IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ)) := by
    apply (surfaceL2Lift_fourier_integrable_quotient_sq hN u.val n (by norm_num : (0 : ℝ) < 1)).congr
    filter_upwards [ae_restrict_of_ae hca, ae_restrict_mem measurableSet_Ici] with y hy hy1
    rw [hy (lt_of_lt_of_le zero_lt_one hy1)]
  obtain ⟨ρ, hρ⟩ := eq_mul_K_of_weighted_square_integrable hc hr hr' ha hEq hL2
  refine ⟨ρ, ?_⟩
  filter_upwards [ae_restrict_of_ae hca, ae_restrict_mem measurableSet_Ioi] with y hy hy0
  rw [hy hy0, hρ y hy0]
  have heq : a * y = 2 * Real.pi * ((n.natAbs : ℝ) * y) := by dsimp [a]; ring
  rw [heq, Complex.ofReal_mul]
  ring

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralProbe/EigenCoefficients.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare PoincareBound
open scoped ComplexConjugate

def singleVector {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  poincareL2 hN n (sqrtProfile_continuous (scaledProbe_continuous (1 / 100)) _)
    (div_pos (by norm_num : (0 : ℝ) < 1 / 100)
      (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn))
    (fun y hy => sqrtProfile_heightSupport
      (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn)
      (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1 / 100) hs) hy)

def exceptionalCoefficient {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N))
    (r : ℝ) (n : ℤ) : ℂ :=
  if hn : n = 0 then 0 else
    conj (inner ℂ u (singleVector hN n hn)) / (besselAverage r (1 / 100) : ℂ)

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/TauCetiPort/Hecke/Gamma0.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

The right-coset construction follows TauCeti.NumberTheory.HeckeRing.Basic
at eae3d0281f10c1d28b98a69ddeecec5e0144efb2.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup CuspNormalizer
open SpectralGap MaassPoincare DoubleCoset
open scoped MatrixGroups Pointwise

noncomputable section

theorem dilation_conjugate_mem_iff {N p : ℕ} (hp : 0 < p) (γ : SL(2, ℤ)) :
    widthDilation hp * realEmbedding γ * (widthDilation hp)⁻¹ ∈ realGamma0 N ↔
      γ ∈ Gamma0 (N * p) := by
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  constructor
  · rintro ⟨δ, hδ, he⟩
    have hdiv : (N : ℤ) ∣ δ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hδ)
    obtain ⟨k, hk⟩ := hdiv
    have hmul : widthDilation hp * realEmbedding γ = realEmbedding δ * widthDilation hp := by
      rw [he]
      group
    have hc := congrArg (fun A : SL(2, ℝ) => A 1 0) hmul
    change ((!![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹] :
        Matrix (Fin 2) (Fin 2) ℝ) *
        (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 1 0 =
      ((δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) *
        !![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹]) 1 0 at hc
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at hc
    have hc' : (γ 1 0 : ℝ) = (p : ℝ) * (δ 1 0 : ℝ) := by
      have hh := congrArg (fun t : ℝ => Real.sqrt (p : ℝ) * t) hc
      field_simp [hs] at hh
      simpa only [hs2] using hh
    have hcint : γ 1 0 = (p : ℤ) * δ 1 0 := by exact_mod_cast hc'
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨k, by rw [hcint, hk]; push_cast; ring⟩
  · intro hγ
    have hdiv : ((N * p : ℕ) : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
    obtain ⟨k, hk⟩ := hdiv
    have hdet := det_coe γ
    rw [Matrix.det_fin_two] at hdet
    let δ : SL(2, ℤ) := ⟨!![γ 0 0, (p : ℤ) * γ 0 1; (N : ℤ) * k, γ 1 1], by
      rw [Matrix.det_fin_two_of]
      rw [hk] at hdet
      push_cast at hdet
      convert hdet using 1 <;> ring⟩
    have hδ : δ ∈ Gamma0 N := by
      apply Gamma0_mem.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact ⟨k, rfl⟩
    have hc : (γ 1 0 : ℝ) = (N : ℝ) * (p : ℝ) * k := by exact_mod_cast hk
    have hm : widthDilation hp * realEmbedding γ = realEmbedding δ * widthDilation hp := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change (!![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹] *
          (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j =
        ((!![γ 0 0, (p : ℤ) * γ 0 1; (N : ℤ) * k, γ 1 1] :
          Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) *
            !![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹]) i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
      all_goals try rw [hc]
      all_goals field_simp [hs] <;> simp only [hs2] <;> ring
    apply Subgroup.mem_map.mpr
    refine ⟨δ, hδ, ?_⟩
    calc
      realEmbedding δ = (realEmbedding δ * widthDilation hp) * (widthDilation hp)⁻¹ := by group
      _ = _ := by rw [← hm]

abbrev LevelIndex (N p : ℕ) := Gamma0 N ⧸ (Gamma0 (N * p)).subgroupOf (Gamma0 N)

instance levelIndex_finite (N p : ℕ) [NeZero (N * p)] : Finite (LevelIndex N p) :=
  inferInstance

def dilationRep {N p : ℕ} (hp : 0 < p) (q : LevelIndex N p) : SL(2, ℝ) :=
  widthDilation hp * realEmbedding (q.out : SL(2, ℤ))⁻¹

theorem dilation_doubleCoset_eq_iUnion {N p : ℕ} (hp : 0 < p) :
    doubleCoset (widthDilation hp) (realGamma0 N) (realGamma0 N) =
      ⋃ q : LevelIndex N p,
        MulOpposite.op (dilationRep hp q) • (realGamma0 N : Set SL(2, ℝ)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hx
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hb
    let q : LevelIndex N p := QuotientGroup.mk (⟨γ, hγ⟩ : Gamma0 N)⁻¹
    have hi : q.out⁻¹ * (⟨γ, hγ⟩ : Gamma0 N)⁻¹ ∈ (Gamma0 (N * p)).subgroupOf (Gamma0 N) :=
      QuotientGroup.eq.mp (Quotient.out_eq q)
    have hq : (q.out : SL(2, ℤ))⁻¹ * γ⁻¹ ∈ Gamma0 (N * p) := hi
    have hq' : γ * (q.out : SL(2, ℤ)) ∈ Gamma0 (N * p) := by
      simpa using (Gamma0 (N * p)).inv_mem hq
    have hc := (dilation_conjugate_mem_iff hp (γ * (q.out : SL(2, ℤ)))).mpr hq'
    refine Set.mem_iUnion.mpr ⟨q, (mem_rightCoset_iff _).mpr ?_⟩
    simpa [dilationRep, map_mul, mul_assoc] using (realGamma0 N).mul_mem ha hc
  · intro hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
    have hm := (mem_rightCoset_iff _).mp hq
    apply mem_doubleCoset.mpr
    refine ⟨x * (dilationRep hp q)⁻¹, hm,
      realEmbedding (q.out : SL(2, ℤ))⁻¹,
      Subgroup.mem_map_of_mem _ ((Gamma0 N).inv_mem q.out.property), ?_⟩
    simp [dilationRep, mul_assoc]

theorem dilationRep_coset_injective {N p : ℕ} (hp : 0 < p) :
    Function.Injective fun q : LevelIndex N p ↦
      MulOpposite.op (dilationRep hp q) • (realGamma0 N : Set SL(2, ℝ)) := by
  intro q r hqr
  have hm := (rightCoset_eq_iff (realGamma0 N)).mp hqr.symm
  have hc : widthDilation hp * realEmbedding ((q.out : SL(2, ℤ))⁻¹ * r.out) *
      (widthDilation hp)⁻¹ ∈ realGamma0 N := by
    simpa [dilationRep, map_mul, map_inv, mul_assoc] using hm
  have hi := (dilation_conjugate_mem_iff hp _).mp hc
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r, QuotientGroup.eq]
  exact hi

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/EffectiveLevel.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open MaassPoincare

noncomputable section

lemma effective_level_mono {N M : ℕ} (hNM : N ∣ M) :
    effectiveGamma0 M ≤ effectiveGamma0 N :=
  Subgroup.map_mono (SpectralGap.Hecke.gamma0_level_mono hNM)

abbrev EffectiveLevelIndex (N M : ℕ) :=
  effectiveGamma0 N ⧸ (effectiveGamma0 M).subgroupOf (effectiveGamma0 N)

instance effectiveLevelIndex_countable (N M : ℕ) : Countable (EffectiveLevelIndex N M) :=
  Quotient.mk_surjective.countable

instance effectiveLevelIndex_finite (N M : ℕ) [NeZero M] : Finite (EffectiveLevelIndex N M) :=
  inferInstance

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/Trace.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open MeasureTheory Set MaassPoincare
open scoped Pointwise ENNReal

noncomputable section

def relativeTrace (N M : ℕ) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑' q : EffectiveLevelIndex N M, F ((q.out : effectiveModular)⁻¹ • z)

theorem relativeTrace_invariant {N M : ℕ} (F : UpperHalfPlane → ℂ)
    (hinv : ∀ (h : effectiveGamma0 M) z, F (h • z) = F z)
    (g : effectiveGamma0 N) (z : UpperHalfPlane) :
    relativeTrace N M F (g • z) = relativeTrace N M F z := by
  have hterm (q : EffectiveLevelIndex N M) :
      F ((q.out : effectiveModular)⁻¹ • (g • z)) =
        F (((g⁻¹ • q).out : effectiveModular)⁻¹ • z) := by
    have he : (QuotientGroup.mk (g⁻¹ * q.out) : EffectiveLevelIndex N M) =
        QuotientGroup.mk (g⁻¹ • q).out := by
      calc
        _ = g⁻¹ • (QuotientGroup.mk q.out : EffectiveLevelIndex N M) := rfl
        _ = g⁻¹ • q := congrArg (fun r : EffectiveLevelIndex N M => g⁻¹ • r) (Quotient.out_eq q)
        _ = _ := (Quotient.out_eq _).symm
    have hi : (g⁻¹ * q.out)⁻¹ * (g⁻¹ • q).out ∈
        (effectiveGamma0 M).subgroupOf (effectiveGamma0 N) := QuotientGroup.eq.mp he
    have hh := hinv ⟨((g⁻¹ * q.out)⁻¹ * (g⁻¹ • q).out : effectiveGamma0 N).val, hi⟩
      (((g⁻¹ • q).out : effectiveModular)⁻¹ • z)
    change F ((q.out : effectiveModular)⁻¹ • ((g : effectiveModular) • z)) = _
    simpa only [Subgroup.mk_smul, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_inv_rev, inv_inv, mul_smul, smul_inv_smul] using hh
  unfold relativeTrace
  simp_rw [hterm]
  exact (MulAction.toPerm g⁻¹).tsum_eq (fun q : EffectiveLevelIndex N M =>
    F ((q.out : effectiveModular)⁻¹ • z))

def relativeDomain (N M : ℕ) : Set UpperHalfPlane :=
  ⋃ q : EffectiveLevelIndex N M, (q.out : effectiveModular)⁻¹ • congruenceDomain N

lemma relativeDomain_cells_pairwise (N M : ℕ) :
    Pairwise (fun q r : EffectiveLevelIndex N M => Disjoint
      ((q.out : effectiveModular)⁻¹ • congruenceDomain N)
      ((r.out : effectiveModular)⁻¹ • congruenceDomain N)) := by
  intro q r hqr
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  dsimp only at he
  have ha : ((r.out * q.out⁻¹ : effectiveGamma0 N)) • x = y := by
    change ((r.out : effectiveModular) * (q.out : effectiveModular)⁻¹) • x = y
    rw [mul_smul]
    rw [← he, smul_inv_smul]
  have hg := congruenceDomain_unique (r.out * q.out⁻¹) x hx (by rw [ha]; exact hy)
  have hout : q.out = r.out := by
    have hh := congrArg (fun a : effectiveGamma0 N => a * q.out) hg
    simpa using hh.symm
  apply hqr
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r, hout]

lemma relativeDomain_unique {N M : ℕ} (hNM : N ∣ M) (h : effectiveGamma0 M)
    (z : UpperHalfPlane) (hz : z ∈ relativeDomain N M)
    (hhz : h • z ∈ relativeDomain N M) : h = 1 := by
  obtain ⟨q, x, hx, rfl⟩ := Set.mem_iUnion.mp hz
  obtain ⟨r, y, hy, he⟩ := Set.mem_iUnion.mp hhz
  change (r.out : effectiveModular)⁻¹ • y =
    (h : effectiveModular) • ((q.out : effectiveModular)⁻¹ • x) at he
  let hN : effectiveGamma0 N := ⟨h.val, effective_level_mono hNM h.property⟩
  have ha : (r.out * hN * q.out⁻¹) • x = y := by
    change ((r.out : effectiveModular) * (h : effectiveModular) *
      (q.out : effectiveModular)⁻¹) • x = y
    rw [mul_smul, mul_smul]
    rw [← he, smul_inv_smul]
  have hg := congruenceDomain_unique (r.out * hN * q.out⁻¹) x hx (by rw [ha]; exact hy)
  have hq : q.out = r.out * hN := by
    have hh := congrArg (fun a : effectiveGamma0 N => a * q.out) hg
    simpa using hh.symm
  have hqr : q = r := by
    rw [← QuotientGroup.out_eq' q, hq,
      QuotientGroup.mk_mul_of_mem _ (show hN ∈
        (effectiveGamma0 M).subgroupOf (effectiveGamma0 N) from h.property), QuotientGroup.out_eq']
  subst r
  have hhN : hN = 1 := by
    have heq : q.out * hN = q.out * 1 := by simpa using hq.symm
    exact mul_left_cancel heq
  exact Subtype.ext (congrArg (fun g : effectiveGamma0 N => g.val) hhN)

theorem relativeDomain_isFundamentalDomain {N M : ℕ} (hNM : N ∣ M) :
    IsFundamentalDomain (effectiveGamma0 M) (relativeDomain N M) volume := by
  change IsFundamentalDomain (effectiveGamma0 M)
    (⋃ q : EffectiveLevelIndex N M, (q.out : effectiveModular)⁻¹ • congruenceDomain N) volume
  apply IsFundamentalDomain.mk''
    (isOpen_iUnion (fun q : EffectiveLevelIndex N M => (isOpen_congruenceDomain N).smul
      ((q.out : effectiveModular)⁻¹))).measurableSet.nullMeasurableSet
  · filter_upwards [congruenceDomain_ae_covers N] with z hz
    obtain ⟨g, hg⟩ := hz
    let q : EffectiveLevelIndex N M := QuotientGroup.mk g
    have hi : q.out⁻¹ * g ∈ (effectiveGamma0 M).subgroupOf (effectiveGamma0 N) :=
      QuotientGroup.eq.mp (Quotient.out_eq q)
    let h : effectiveGamma0 M := ⟨(q.out⁻¹ * g : effectiveGamma0 N).val, hi⟩
    refine ⟨h, Set.mem_iUnion.mpr ⟨q, g • z, hg, ?_⟩⟩
    change (q.out : effectiveModular)⁻¹ • ((g : effectiveModular) • z) =
      ((q.out : effectiveModular)⁻¹ * (g : effectiveModular)) • z
    exact (mul_smul _ _ _).symm
  · intro h hh
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    rintro z ⟨w, hw, rfl⟩ hz
    exact hh (relativeDomain_unique hNM h w hw hz)
  · intro h
    exact (measurePreserving_smul h volume).quasiMeasurePreserving

lemma lintegral_relativeDomain (N M : ℕ)
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in congruenceDomain N,
      ∑' q : EffectiveLevelIndex N M, F ((q.out : effectiveModular)⁻¹ • z)) =
      ∫⁻ z in relativeDomain N M, F z := by
  have hm (q : EffectiveLevelIndex N M) :
      AEMeasurable (fun z : UpperHalfPlane => F ((q.out : effectiveModular)⁻¹ • z))
        (volume.restrict (congruenceDomain N)) :=
    (hF.comp (measurable_const_smul ((q.out : effectiveModular)⁻¹))).aemeasurable
  rw [lintegral_tsum hm]
  calc
    _ = ∑' q : EffectiveLevelIndex N M,
        ∫⁻ z in (q.out : effectiveModular)⁻¹ • congruenceDomain N, F z := by
      apply tsum_congr
      intro q
      have hh := (effective_measurePreserving ((q.out : effectiveModular)⁻¹)).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) F (congruenceDomain N)
      rwa [Set.image_smul] at hh
    _ = ∫⁻ z in relativeDomain N M, F z :=
      (lintegral_iUnion (fun q : EffectiveLevelIndex N M => ((isOpen_congruenceDomain N).smul
        ((q.out : effectiveModular)⁻¹)).measurableSet)
        (relativeDomain_cells_pairwise N M) F).symm

theorem lintegral_relative_trace {N M : ℕ} (hNM : N ∣ M)
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (h : effectiveGamma0 M) z, F (h • z) = F z) :
    (∫⁻ z in congruenceDomain N,
      ∑' q : EffectiveLevelIndex N M, F ((q.out : effectiveModular)⁻¹ • z)) =
      ∫⁻ z in congruenceDomain M, F z := by
  rw [lintegral_relativeDomain N M F hF]
  exact (relativeDomain_isFundamentalDomain hNM).setLIntegral_eq
    (isFundamentalDomain_congruenceDomain M) F hinv

theorem integral_relative_trace {N M : ℕ} (hNM : N ∣ M)
    [Fintype (EffectiveLevelIndex N M)] (F : UpperHalfPlane → ℂ)
    (hF : IntegrableOn F (congruenceDomain M))
    (hinv : ∀ (h : effectiveGamma0 M) z, F (h • z) = F z) :
    (∫ z in congruenceDomain M, F z) =
      ∑ q : EffectiveLevelIndex N M,
        ∫ z in congruenceDomain N, F ((q.out : effectiveModular)⁻¹ • z) := by
  have hrel : IntegrableOn F (relativeDomain N M) :=
    ((relativeDomain_isFundamentalDomain hNM).integrableOn_iff
      (isFundamentalDomain_congruenceDomain M) hinv).mpr hF
  calc
    _ = ∫ z in relativeDomain N M, F z :=
      (isFundamentalDomain_congruenceDomain M).setIntegral_eq
        (relativeDomain_isFundamentalDomain hNM) hinv
    _ = ∑ q : EffectiveLevelIndex N M,
        ∫ z in (q.out : effectiveModular)⁻¹ • congruenceDomain N, F z :=
      integral_iUnion_fintype (fun q => ((isOpen_congruenceDomain N).smul
        ((q.out : effectiveModular)⁻¹)).measurableSet)
        (relativeDomain_cells_pairwise N M)
        (fun q => hrel.mono_set (show (q.out : effectiveModular)⁻¹ • congruenceDomain N ⊆
          ⋃ r : EffectiveLevelIndex N M, (r.out : effectiveModular)⁻¹ • congruenceDomain N from
            Set.subset_iUnion (fun r : EffectiveLevelIndex N M =>
              (r.out : effectiveModular)⁻¹ • congruenceDomain N) q))
    _ = _ := Finset.sum_congr rfl (fun q _ => by
      have hh := (effective_measurePreserving ((q.out : effectiveModular)⁻¹)).setIntegral_image_emb
        (measurableEmbedding_const_smul _) F (congruenceDomain N)
      simpa only [Set.image_smul] using hh)

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/LevelIndexEquiv.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open MaassPoincare CongruenceSubgroup
open scoped MatrixGroups

noncomputable section

lemma effectiveProjection_ker_le_Gamma0 (M : ℕ) : effectiveProjection.ker ≤ Gamma0 M := by
  intro γ hγ
  have he : modularProjective γ = 1 := congrArg (fun g : effectiveModular => g.val) hγ
  rcases (modularProjective_eq_one_iff γ).mp he with rfl | rfl
  · exact (Gamma0 M).one_mem
  · apply Gamma0_mem.mpr
    simp

lemma effectiveGamma0_comap (M : ℕ) :
    (effectiveGamma0 M).comap effectiveProjection = Gamma0 M :=
  Subgroup.comap_map_eq_self (effectiveProjection_ker_le_Gamma0 M)

def levelIndexEquiv (N p : ℕ) : LevelIndex N p ≃ EffectiveLevelIndex N (N * p) := by
  let f : LevelIndex N p → EffectiveLevelIndex N (N * p) :=
    Quotient.map' (gammaEffectiveProjection N) (fun a b hab => by
      apply QuotientGroup.leftRel_apply.mpr
      have hi' : a⁻¹ * b ∈ (Gamma0 (N * p)).subgroupOf (Gamma0 N) :=
        QuotientGroup.leftRel_apply.mp hab
      have hi : (a.val)⁻¹ * b.val ∈ Gamma0 (N * p) := hi'
      have hm : effectiveProjection (a.val⁻¹ * b.val) ∈ effectiveGamma0 (N * p) :=
        Subgroup.mem_map_of_mem effectiveProjection hi
      change ((gammaEffectiveProjection N a).val)⁻¹ * (gammaEffectiveProjection N b).val ∈
        effectiveGamma0 (N * p)
      change (effectiveProjection a.val)⁻¹ * effectiveProjection b.val ∈ effectiveGamma0 (N * p)
      simpa only [map_mul, map_inv] using hm)
  apply Equiv.ofBijective f
  constructor
  · intro q r he
    induction q using Quotient.inductionOn with | h a =>
      induction r using Quotient.inductionOn with | h b =>
        apply Quotient.sound
        apply QuotientGroup.leftRel_apply.mpr
        have hi := QuotientGroup.eq.mp he
        change ((gammaEffectiveProjection N a).val)⁻¹ * (gammaEffectiveProjection N b).val ∈
          effectiveGamma0 (N * p) at hi
        change (effectiveProjection a.val)⁻¹ * effectiveProjection b.val ∈ effectiveGamma0 (N * p) at hi
        have hi' : effectiveProjection (a.val⁻¹ * b.val) ∈ effectiveGamma0 (N * p) := by
          simpa only [map_mul, map_inv] using hi
        change a.val⁻¹ * b.val ∈ Gamma0 (N * p)
        rw [← effectiveGamma0_comap (N * p)]
        exact hi'
  · intro q
    induction q using Quotient.inductionOn with | h γ =>
      obtain ⟨δ, rfl⟩ := gammaEffectiveProjection_surjective N γ
      exact ⟨QuotientGroup.mk δ, rfl⟩

@[simp] theorem levelIndexEquiv_mk (N p : ℕ) (γ : Gamma0 N) :
    levelIndexEquiv N p (QuotientGroup.mk γ) = QuotientGroup.mk (gammaEffectiveProjection N γ) := rfl

theorem levelIndex_card (N p : ℕ) :
    Nat.card (LevelIndex N p) = Nat.card (EffectiveLevelIndex N (N * p)) :=
  Nat.card_congr (levelIndexEquiv N p)

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/IntegralModel.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer SpectralGap
open scoped MatrixGroups

noncomputable section

def integralSL {p : ℕ} (hp : 0 < p) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = (p : ℤ)) : SL(2, ℝ) :=
  ⟨(Real.sqrt (p : ℝ))⁻¹ • A.map (Int.castRingHom ℝ), by
    have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
    have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
    have hd : (A.map (Int.castRingHom ℝ)).det = (p : ℝ) := by
      exact ((Int.castRingHom ℝ).map_det A).symm.trans
        (by change (A.det : ℝ) = (p : ℝ); exact_mod_cast hA)
    rw [Matrix.det_smul, hd]
    norm_num only [Fintype.card_fin]
    rw [inv_pow, hs2]
    exact inv_mul_cancel₀ (by exact_mod_cast hp.ne')⟩

@[simp] lemma integralSL_apply {p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (p : ℤ)) (i j : Fin 2) :
    integralSL hp A hA i j = (Real.sqrt (p : ℝ))⁻¹ * (A i j : ℝ) := rfl

theorem integralSL_intertwine {p : ℕ} (hp : 0 < p)
    (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (p : ℤ)) (hB : B.det = (p : ℤ))
    (γ δ : SL(2, ℤ)) (he : A * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * B) :
    integralSL hp A hA * realEmbedding γ = realEmbedding δ * integralSL hp B hB := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hh := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => (C i j : ℝ)) he
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul] at hh
  change ((Real.sqrt (p : ℝ))⁻¹ • A.map (Int.castRingHom ℝ) *
    (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j =
      ((δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) *
        ((Real.sqrt (p : ℝ))⁻¹ • B.map (Int.castRingHom ℝ))) i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.map_apply,
    Int.coe_castRingHom, smul_eq_mul]
  linear_combination (Real.sqrt (p : ℝ))⁻¹ * hh

theorem integralSL_matrix_eq {p : ℕ} (hp : 0 < p)
    (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (p : ℤ)) (hB : B.det = (p : ℤ))
    (γ δ : SL(2, ℤ))
    (he : integralSL hp A hA * realEmbedding γ = realEmbedding δ * integralSL hp B hB) :
    A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * B := by
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  ext i j
  have hh := congrArg (fun g : SL(2, ℝ) => g i j) he
  change ((Real.sqrt (p : ℝ))⁻¹ • A.map (Int.castRingHom ℝ) *
    (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j =
      ((δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) *
        ((Real.sqrt (p : ℝ))⁻¹ • B.map (Int.castRingHom ℝ))) i j at hh
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.map_apply,
    Int.coe_castRingHom, smul_eq_mul] at hh
  field_simp [hs] at hh
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact_mod_cast hh

def diagMatrix (p : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![(p : ℤ), 0; 0, 1]

def upperMatrix (p : ℕ) (j : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, j; 0, (p : ℤ)]

@[simp] lemma det_diagMatrix (p : ℕ) : (diagMatrix p).det = (p : ℤ) := by
  simp [diagMatrix, Matrix.det_fin_two_of]

@[simp] lemma det_upperMatrix (p : ℕ) (j : ℤ) : (upperMatrix p j).det = (p : ℤ) := by
  simp [upperMatrix, Matrix.det_fin_two_of]

lemma integralSL_diagMatrix {p : ℕ} (hp : 0 < p) :
    integralSL hp (diagMatrix p) (det_diagMatrix p) = widthDilation hp := by
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [integralSL_apply, diagMatrix, widthDilation]
  field_simp [hs]
  exact hs2.symm

def upperReal {p : ℕ} (hp : 0 < p) (j : ℤ) : SL(2, ℝ) :=
  integralSL hp (upperMatrix p j) (det_upperMatrix p j)

lemma upperReal_zero {p : ℕ} (hp : 0 < p) : upperReal hp 0 = (widthDilation hp)⁻¹ := by
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  apply eq_inv_iff_mul_eq_one.mpr
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change (((Real.sqrt (p : ℝ))⁻¹ • (upperMatrix p 0).map (Int.castRingHom ℝ)) *
    !![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹]) i j =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    norm_num [upperMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  all_goals field_simp [hs]
  all_goals nlinarith [hs2]

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/InverseCoset.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: Chris Birkbeck, The Tau Ceti contributors

The Bezout matrices follow the adjugate construction in
TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets at
eae3d0281f10c1d28b98a69ddeecec5e0144efb2.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer CongruenceSubgroup SpectralGap DoubleCoset
open scoped MatrixGroups Pointwise

noncomputable section

theorem dilation_inv_mem_doubleCoset {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    (widthDilation hp)⁻¹ ∈ doubleCoset (widthDilation hp) (realGamma0 N) (realGamma0 N) := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hpN
  let σ : SL(2, ℤ) := ⟨!![u, -v; (N : ℤ), (p : ℤ)], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  let γ : SL(2, ℤ) := ⟨!![u * (p : ℤ), -v; (N : ℤ), 1], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  have hσ : σ ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    simp [σ]
  have hγ : γ ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    simp [γ]
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  have hm : widthDilation hp * realEmbedding σ * widthDilation hp = realEmbedding γ := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change ((!![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹] *
      (σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) *
        !![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹]) i j =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j
    fin_cases i <;> fin_cases j <;>
      norm_num [σ, γ, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, Matrix.map_apply]
    all_goals field_simp [hs]
    all_goals ring_nf
    all_goals simp [hs2]
    all_goals ring
  apply mem_doubleCoset.mpr
  refine ⟨realEmbedding σ, Subgroup.mem_map_of_mem _ hσ,
    realEmbedding γ⁻¹, Subgroup.mem_map_of_mem _ ((Gamma0 N).inv_mem hγ), ?_⟩
  calc
    (widthDilation hp)⁻¹ =
        (widthDilation hp)⁻¹ * (widthDilation hp * realEmbedding σ * widthDilation hp) *
          realEmbedding γ⁻¹ := by rw [hm, map_inv]; group
    _ = _ := by rw [map_inv]; group

theorem dilation_doubleCoset_inv_eq {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    doubleCoset (widthDilation hp)⁻¹ (realGamma0 N) (realGamma0 N) =
      doubleCoset (widthDilation hp) (realGamma0 N) (realGamma0 N) :=
  doubleCoset_eq_of_mem (dilation_inv_mem_doubleCoset hp hpN)

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/PrimeFactor.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

Adapted from TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimeCosets
and Gamma0.UpperTriFactorization at eae3d0281f10c1d28b98a69ddeecec5e0144efb2.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer CongruenceSubgroup SpectralGap DoubleCoset
open scoped MatrixGroups Pointwise

noncomputable section

def primeReal {p : ℕ} (hp : 0 < p) : Option (Fin p) → SL(2, ℝ)
  | none => widthDilation hp
  | some j => upperReal hp (j : ℕ)

theorem exists_primeReal_factor {N p : ℕ} (hp : p.Prime) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 N) :
    ∃ (i : Option (Fin p)) (δ : SL(2, ℤ)), δ ∈ Gamma0 N ∧
      (widthDilation hp.pos)⁻¹ * realEmbedding γ = realEmbedding δ * primeReal hp.pos i := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hdet
  by_cases hpa : (p : ℤ) ∣ γ 0 0
  · obtain ⟨a, ha⟩ := hpa
    let δ : SL(2, ℤ) := ⟨!![a, γ 0 1; γ 1 0, (p : ℤ) * γ 1 1], by
      rw [Matrix.det_fin_two_of]
      linear_combination hdet - γ 1 1 * ha⟩
    have hδ : δ ∈ Gamma0 N := by
      apply Gamma0_mem.mpr
      exact Gamma0_mem.mp hγ
    have hm : upperMatrix p 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ : Matrix (Fin 2) (Fin 2) ℤ) * diagMatrix p := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperMatrix, diagMatrix, δ, Matrix.mul_apply, Fin.sum_univ_two, ha, mul_comm]
    have he := integralSL_intertwine hp.pos (upperMatrix p 0) (diagMatrix p)
      (det_upperMatrix p 0) (det_diagMatrix p) γ δ hm
    change upperReal hp.pos 0 * realEmbedding γ = realEmbedding δ *
      integralSL hp.pos (diagMatrix p) (det_diagMatrix p) at he
    rw [upperReal_zero, integralSL_diagMatrix] at he
    exact ⟨none, δ, hδ, he⟩
  · have ha : ((γ 0 0 : ℤ) : ZMod p) ≠ 0 := by
      exact fun h => hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    let x : ZMod p := ((γ 0 0 : ℤ) : ZMod p)⁻¹ * ((γ 0 1 : ℤ) : ZMod p)
    let j : Fin p := ⟨x.val, ZMod.val_lt x⟩
    have hj : ((j : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
    have hdvd : (p : ℤ) ∣ γ 0 1 - γ 0 0 * (j : ℕ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hj]
      dsimp [x]
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_self]
    obtain ⟨k, hk⟩ := hdvd
    let δ : SL(2, ℤ) := ⟨!![γ 0 0, k; (p : ℤ) * γ 1 0, γ 1 1 - γ 1 0 * (j : ℕ)], by
      rw [Matrix.det_fin_two_of]
      linear_combination hdet + γ 1 0 * hk⟩
    have hδ : δ ∈ Gamma0 N := by
      apply Gamma0_mem.mpr
      change (((p : ℤ) * γ 1 0 : ℤ) : ZMod N) = 0
      push_cast
      rw [Gamma0_mem.mp hγ, mul_zero]
    have hm : upperMatrix p 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ : Matrix (Fin 2) (Fin 2) ℤ) * upperMatrix p (j : ℕ) := by
      ext i l
      fin_cases i <;> fin_cases l <;>
        simp [upperMatrix, δ, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hk
      · ring
    have he := integralSL_intertwine hp.pos (upperMatrix p 0) (upperMatrix p (j : ℕ))
      (det_upperMatrix p 0) (det_upperMatrix p (j : ℕ)) γ δ hm
    change upperReal hp.pos 0 * realEmbedding γ = realEmbedding δ * upperReal hp.pos (j : ℕ) at he
    rw [upperReal_zero] at he
    exact ⟨some j, δ, hδ, he⟩

lemma upperReal_eq_invD_mul_T {p : ℕ} (hp : 0 < p) (j : ℤ) :
    upperReal hp j = (widthDilation hp)⁻¹ * realEmbedding (ModularGroup.T ^ j) := by
  have hm : upperMatrix p 0 * (ModularGroup.T ^ j : SL(2, ℤ)).val =
      (1 : SL(2, ℤ)).val * upperMatrix p j := by
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [upperMatrix, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
  have he := integralSL_intertwine hp (upperMatrix p 0) (upperMatrix p j)
    (det_upperMatrix p 0) (det_upperMatrix p j) (ModularGroup.T ^ j) 1 hm
  change upperReal hp 0 * realEmbedding (ModularGroup.T ^ j) = realEmbedding 1 * upperReal hp j at he
  rw [upperReal_zero, map_one, one_mul] at he
  exact he.symm

theorem primeReal_mem_doubleCoset {N p : ℕ} (hp : p.Prime) (hpN : p.Coprime N)
    (i : Option (Fin p)) :
    primeReal hp.pos i ∈ doubleCoset (widthDilation hp.pos) (realGamma0 N) (realGamma0 N) := by
  cases i with
  | none => exact mem_doubleCoset_self _ _ _
  | some j =>
    rw [← dilation_doubleCoset_inv_eq hp.pos hpN]
    apply mem_doubleCoset.mpr
    refine ⟨1, (realGamma0 N).one_mem, realEmbedding (ModularGroup.T ^ (j : ℤ)), ?_, ?_⟩
    · apply Subgroup.mem_map_of_mem
      apply Gamma0_mem.mpr
      change ((((ModularGroup.T ^ (j : ℤ) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod N) = 0
      rw [ModularGroup.coe_T_zpow]
      simp
    · simpa only [primeReal, one_mul] using upperReal_eq_invD_mul_T hp.pos (j : ℤ)

theorem prime_doubleCoset_eq_iUnion {N p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) :
    doubleCoset (widthDilation hp.pos) (realGamma0 N) (realGamma0 N) =
      ⋃ i : Option (Fin p), MulOpposite.op (primeReal hp.pos i) •
        (realGamma0 N : Set SL(2, ℝ)) := by
  ext x
  constructor
  · intro hx
    rw [← dilation_doubleCoset_inv_eq hp.pos hpN] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hx
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hb
    obtain ⟨i, δ, hδ, he⟩ := exists_primeReal_factor hp γ hγ
    refine Set.mem_iUnion.mpr ⟨i, (mem_rightCoset_iff _).mpr ?_⟩
    have heq : a * (widthDilation hp.pos)⁻¹ * realEmbedding γ * (primeReal hp.pos i)⁻¹ =
        a * realEmbedding δ := by rw [mul_assoc a, he]; group
    rw [heq]
    exact (realGamma0 N).mul_mem ha (Subgroup.mem_map_of_mem _ hδ)
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hm := (mem_rightCoset_iff _).mp hi
    obtain ⟨a, ha, b, hb, he⟩ := mem_doubleCoset.mp (primeReal_mem_doubleCoset hp hpN i)
    apply mem_doubleCoset.mpr
    refine ⟨x * (primeReal hp.pos i)⁻¹ * a, (realGamma0 N).mul_mem hm ha, b, hb, ?_⟩
    rw [mul_assoc _ a, mul_assoc _ (a * widthDilation hp.pos), ← he]
    group

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/Representatives.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open DoubleCoset MaassPoincare CuspNormalizer SpectralGap
open scoped MatrixGroups Pointwise

noncomputable section

theorem dilation_tsum_eq_of_rightCosets {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    {ι : Type*} [Fintype ι] (a : ι → SL(2, ℝ))
    (hcover : doubleCoset (widthDilation hp) (realGamma0 N) (realGamma0 N) =
      ⋃ i, MulOpposite.op (a i) • (realGamma0 N : Set SL(2, ℝ)))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (realGamma0 N : Set SL(2, ℝ)))
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ h ∈ realGamma0 N, ∀ z, f (h • z) = f z) (z : UpperHalfPlane) :
    ∑' q : LevelIndex N p, f (dilationRep hp q • z) = ∑ i, f (a i • z) := by
  letI : NeZero (N * p) := ⟨(Nat.mul_pos hN hp).ne'⟩
  letI : Fintype (LevelIndex N p) := Fintype.ofFinite _
  obtain ⟨φ, hφ, -⟩ := exists_bijective_coset_eq (realGamma0 N) (realGamma0 N)
    (widthDilation hp) (dilationRep hp)
    (dilation_doubleCoset_eq_iUnion hp) (dilationRep_coset_injective hp)
  letI : Fintype (RightIndex (realGamma0 N) (realGamma0 N) (widthDilation hp)) :=
    Fintype.ofEquiv (LevelIndex N p) (Equiv.ofBijective φ hφ)
  have he := weightZeroSum_eq_of_rightCosets (realGamma0 N) (realGamma0 N) (widthDilation hp)
    (dilationRep hp) a (dilation_doubleCoset_eq_iUnion hp) (dilationRep_coset_injective hp)
      hcover hinj f hf
  simpa only [tsum_fintype, weightZeroSum] using congrFun he z

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/CuspFactor.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer SpectralGap
open scoped MatrixGroups

noncomputable section

structure UpperIntegral (p : ℕ) where
  a : ℕ
  d : ℕ
  b : ℤ
  apos : 0 < a
  dpos : 0 < d
  det : a * d = p

namespace UpperIntegral

def matrix {p : ℕ} (U : UpperIntegral p) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(U.a : ℤ), U.b; 0, (U.d : ℤ)]

theorem det_matrix {p : ℕ} (U : UpperIntegral p) : U.matrix.det = (p : ℤ) := by
  simp only [matrix, Matrix.det_fin_two_of, mul_zero, sub_zero]
  exact_mod_cast U.det

def element {p : ℕ} (U : UpperIntegral p) (hp : 0 < p) : SL(2, ℝ) :=
  integralSL hp U.matrix U.det_matrix

end UpperIntegral

theorem integralSL_upper_factor {p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (p : ℤ)) :
    ∃ (δ : SL(2, ℤ)) (U : UpperIntegral p),
      U.a = Int.gcd (A 0 0) (A 1 0) ∧
        integralSL hp A hA = realEmbedding δ * U.element hp := by
  have hcol : A 0 0 ≠ 0 ∨ A 1 0 ≠ 0 := by
    by_contra hh
    push_neg at hh
    have hd := hA
    rw [Matrix.det_fin_two, hh.1, hh.2] at hd
    norm_num at hd
    omega
  have hg : 0 < Int.gcd (A 0 0) (A 1 0) := by
    rcases hcol with h | h
    · exact Int.gcd_pos_of_ne_zero_left _ h
    · rw [Int.gcd_comm]
      exact Int.gcd_pos_of_ne_zero_left _ h
  let g := Int.gcd (A 0 0) (A 1 0)
  obtain ⟨a, c, hac, ha, hc⟩ := Int.exists_gcd_one hg
  change A 0 0 = a * (g : ℤ) at ha
  change A 1 0 = c * (g : ℤ) at hc
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hac
  let δ : SL(2, ℤ) := ⟨!![a, -v; c, u], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  let ε : SL(2, ℤ) := ⟨!![u, v; -c, a], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  have hδε : δ * ε = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (δ.val * ε.val) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
    fin_cases i <;> fin_cases j <;> simp [δ, ε, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals try ring
    all_goals linear_combination huv
  let B : Matrix (Fin 2) (Fin 2) ℤ := ε.val * A
  have hb00 : B 0 0 = (g : ℤ) := by
    change (ε.val * A) 0 0 = (g : ℤ)
    simp [ε, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [ha, hc]
    linear_combination (g : ℤ) * huv
  have hb10 : B 1 0 = 0 := by
    change (ε.val * A) 1 0 = 0
    simp [ε, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [ha, hc]
    ring
  have hdetB : B.det = (p : ℤ) := by
    change (ε.val * A).det = (p : ℤ)
    rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, one_mul]
    exact hA
  have hprod : (g : ℤ) * B 1 1 = (p : ℤ) := by
    rw [Matrix.det_fin_two, hb00, hb10, mul_zero, sub_zero] at hdetB
    exact hdetB
  have hd : 0 < B 1 1 := by
    have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
    nlinarith
  have hdn : ((B 1 1).toNat : ℤ) = B 1 1 := Int.toNat_of_nonneg hd.le
  have hudet : g * (B 1 1).toNat = p := by
    have hh : (g : ℤ) * ((B 1 1).toNat : ℤ) = (p : ℤ) := by
      rw [hdn]
      exact hprod
    exact_mod_cast hh
  let U : UpperIntegral p :=
    { a := g
      d := (B 1 1).toNat
      b := B 0 1
      apos := hg
      dpos := by omega
      det := hudet }
  have hBU : B = U.matrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UpperIntegral.matrix, U, hb00, hb10, hdn]
  have he : A * (1 : SL(2, ℤ)).val = δ.val * U.matrix := by
    rw [← hBU]
    change A * 1 = δ.val * (ε.val * A)
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, hδε]
    simp
  have hn := integralSL_intertwine hp A U.matrix hA U.det_matrix 1 δ he
  rw [map_one, mul_one] at hn
  exact ⟨δ, U, rfl, hn⟩

theorem integralSL_mul_upper_factor {p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (p : ℤ)) (γ : SL(2, ℤ)) :
    ∃ (δ : SL(2, ℤ)) (U : UpperIntegral p),
      integralSL hp A hA * realEmbedding γ = realEmbedding δ * U.element hp := by
  let B := A * γ.val
  have hB : B.det = (p : ℤ) := by
    simp only [B, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, mul_one, hA]
  obtain ⟨δ, U, -, he⟩ := integralSL_upper_factor hp B hB
  have hm : A * γ.val = (1 : SL(2, ℤ)).val * B := by simp [B]
  have hn := integralSL_intertwine hp A B hA hB γ 1 hm
  rw [map_one, one_mul, he] at hn
  exact ⟨δ, U, hn⟩

theorem primeReal_mul_upper_factor {p : ℕ} (hp : 0 < p)
    (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    ∃ (δ : SL(2, ℤ)) (U : UpperIntegral p),
      primeReal hp i * realEmbedding γ = realEmbedding δ * U.element hp := by
  cases i with
  | none =>
    simpa only [primeReal, integralSL_diagMatrix] using
      integralSL_mul_upper_factor hp (diagMatrix p) (det_diagMatrix p) γ
  | some j =>
    exact integralSL_mul_upper_factor hp (upperMatrix p (j : ℕ)) (det_upperMatrix p _) γ

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/CuspAffine.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke.UpperIntegral

open scoped MatrixGroups

noncomputable section

def affineScale {p : ℕ} (U : UpperIntegral p) : ℚ := (U.a : ℚ) / U.d

def affineShift {p : ℕ} (U : UpperIntegral p) : ℚ := (U.b : ℚ) / U.d

theorem affineScale_pos {p : ℕ} (U : UpperIntegral p) : 0 < U.affineScale :=
  div_pos (by exact_mod_cast U.apos) (by exact_mod_cast U.dpos)

theorem affineScale_mul_level {p : ℕ} (U : UpperIntegral p) :
    U.affineScale * (p : ℚ) = (U.a : ℚ) ^ 2 := by
  unfold affineScale
  have hdet : (U.a : ℚ) * (U.d : ℚ) = (p : ℚ) := by exact_mod_cast U.det
  rw [← hdet]
  have hd : (U.d : ℚ) ≠ 0 := by exact_mod_cast U.dpos.ne'
  push_cast
  field_simp [hd] <;> ring

theorem coe_element_smul {p : ℕ} (U : UpperIntegral p) (hp : 0 < p) (z : UpperHalfPlane) :
    ((U.element hp • z : UpperHalfPlane) : ℂ) = ((U.a : ℂ) * z + U.b) / (U.d : ℂ) := by
  have hs : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < p by exact_mod_cast hp)
  have hd : (U.d : ℂ) ≠ 0 := by exact_mod_cast U.dpos.ne'
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [element, integralSL_apply]
  norm_num [matrix]
  field_simp [hs, hd]

theorem coe_element_smul_affine {p : ℕ} (U : UpperIntegral p) (hp : 0 < p) (z : UpperHalfPlane) :
    ((U.element hp • z : UpperHalfPlane) : ℂ) = (U.affineScale : ℂ) * z + (U.affineShift : ℂ) := by
  rw [coe_element_smul]
  have hd : (U.d : ℂ) ≠ 0 := by exact_mod_cast U.dpos.ne'
  simp only [affineScale, affineShift]
  push_cast
  field_simp [hd]

end

end Erdos287.TauCetiPort.Hecke.UpperIntegral
end
end

-- Source: Erdos287/TauCetiPort/Hecke/AtkinLehner.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer CongruenceSubgroup SpectralGap
open scoped MatrixGroups

noncomputable section

lemma hecke_bezout {N p : ℕ} (hpN : p.Coprime N) :
    (p : ℤ) * Nat.gcdA p N + (N : ℤ) * Nat.gcdB p N = 1 := by
  have hh := Nat.gcd_eq_gcd_ab p N
  rw [hpN.gcd_eq_one] at hh
  exact hh.symm

def heckeAtkinLehnerData {N p : ℕ} (hpN : p.Coprime N) : CuspNormalizer.Data p N where
  a := Nat.gcdA p N
  b := -Nat.gcdB p N
  c := 1
  d := 1
  bezout := by simpa using hecke_bezout hpN

def heckeSigma {N p : ℕ} (hpN : p.Coprime N) : SL(2, ℤ) :=
  ⟨!![Nat.gcdA p N, -Nat.gcdB p N; (N : ℤ), (p : ℤ)], by
    rw [Matrix.det_fin_two_of]
    linear_combination hecke_bezout hpN⟩

theorem heckeSigma_mem {N p : ℕ} (hpN : p.Coprime N) : heckeSigma hpN ∈ Gamma0 N := by
  apply Gamma0_mem.mpr
  simp [heckeSigma]

theorem heckeAtkinLehner_eq_sigma_dilation {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    (heckeAtkinLehnerData hpN).element hp = realEmbedding (heckeSigma hpN) * widthDilation hp := by
  let w := heckeAtkinLehnerData hpN
  have hm : w.integralMatrix * (1 : SL(2, ℤ)).val =
      (heckeSigma hpN).val * diagMatrix p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w, heckeAtkinLehnerData, CuspNormalizer.Data.integralMatrix,
        heckeSigma, diagMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring
  have he := integralSL_intertwine hp w.integralMatrix (diagMatrix p)
    w.det_integralMatrix (det_diagMatrix p) 1 (heckeSigma hpN) hm
  have hw : integralSL hp w.integralMatrix w.det_integralMatrix = w.element hp := rfl
  rw [hw, map_one, mul_one, integralSL_diagMatrix] at he
  exact he

def heckeAtkinLehnerSquare {N p : ℕ} (hpN : p.Coprime N) : SL(2, ℤ) :=
  ⟨!![(p : ℤ) * Nat.gcdA p N ^ 2 - (N : ℤ) * Nat.gcdB p N,
      -Nat.gcdB p N * (Nat.gcdA p N + 1);
      (p : ℤ) * N * (Nat.gcdA p N + 1), (p : ℤ) - (N : ℤ) * Nat.gcdB p N], by
    rw [Matrix.det_fin_two_of]
    have hh := congrArg (fun n : ℤ => n ^ 2) (hecke_bezout hpN)
    linear_combination hh⟩

theorem heckeAtkinLehnerSquare_mem {N p : ℕ} (hpN : p.Coprime N) :
    heckeAtkinLehnerSquare hpN ∈ Gamma0 (N * p) := by
  apply Gamma0_mem.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  refine ⟨Nat.gcdA p N + 1, ?_⟩
  change (p : ℤ) * N * (Nat.gcdA p N + 1) = ((N * p : ℕ) : ℤ) * (Nat.gcdA p N + 1)
  push_cast
  ring

lemma integralSL_square {p : ℕ} (hp : 0 < p) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = (p : ℤ)) (δ : SL(2, ℤ))
    (he : A * A = (p : ℤ) • (δ : Matrix (Fin 2) (Fin 2) ℤ)) :
    integralSL hp A hA * integralSL hp A hA = realEmbedding δ := by
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hh := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => (C i j : ℝ)) he
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul, Int.cast_natCast] at hh
  change (((Real.sqrt (p : ℝ))⁻¹ • A.map (Int.castRingHom ℝ)) *
    ((Real.sqrt (p : ℝ))⁻¹ • A.map (Int.castRingHom ℝ))) i j =
      ((δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.map_apply,
    Int.coe_castRingHom, smul_eq_mul]
  field_simp [hs]
  rw [hs2]
  linear_combination hh

theorem heckeAtkinLehner_square {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    (heckeAtkinLehnerData hpN).element hp * (heckeAtkinLehnerData hpN).element hp =
      realEmbedding (heckeAtkinLehnerSquare hpN) := by
  let w := heckeAtkinLehnerData hpN
  have hm : w.integralMatrix * w.integralMatrix =
      (p : ℤ) • (heckeAtkinLehnerSquare hpN).val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w, heckeAtkinLehnerData, CuspNormalizer.Data.integralMatrix,
        heckeAtkinLehnerSquare, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring
  exact integralSL_square hp w.integralMatrix w.det_integralMatrix _ hm

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/KuznetsovRadial/SameSignOrder.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 1400000 in
def regularized01Term (b w : ℂ) (n : ℕ) : ℂ :=
  w ^ n / ((n.factorial : ℂ) * Complex.Gamma (b + n))

set_option maxHeartbeats 1400000 in
lemma regularized01_eq_tsum (b w : ℂ) :
    Complex.regularizedHGFun 0 {b} w = ∑' n : ℕ, regularized01Term b w n := by
  change (∑' n : ℕ, Complex.regularizedHGFunSeries 0 {b} n (fun _ => w)) = _
  apply tsum_congr
  intro n
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, regularized01Term]
  ring

set_option maxHeartbeats 1400000 in
lemma summable_regularized01Term (b w : ℂ) : Summable (regularized01Term b w) := by
  have hs : Summable (fun n : ℕ => Complex.regularizedHGFunSeries 0 {b} n (fun _ => w)) :=
    (Complex.regularizedHGFunSeries 0 {b}).summable
      (by simp [Complex.radius_regularizedHGFunSeries_zero_eq_top])
  apply hs.congr
  intro n
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, regularized01Term]
  ring

set_option maxHeartbeats 1400000 in
lemma regularized01Term_zero (b w : ℂ) : regularized01Term b w 0 = (Complex.Gamma b)⁻¹ := by
  simp only [regularized01Term, pow_zero, Nat.factorial_zero, Nat.cast_one, add_zero,
    Nat.cast_zero, one_mul, one_div]

set_option maxHeartbeats 1400000 in
lemma regularized01Term_contiguous (b w : ℂ) (n : ℕ) :
    regularized01Term b w (n + 1) = b * regularized01Term (b + 1) w (n + 1) +
      w * regularized01Term (b + 2) w n := by
  have hΓ := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b + (n + 1 : ℕ))
  have h₁ : b + 1 + (n + 1 : ℕ) = b + (n + 1 : ℕ) + 1 := by ring
  have h₂ : b + 2 + (n : ℂ) = b + (n + 1 : ℕ) + 1 := by push_cast; ring
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [regularized01Term, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    div_eq_mul_inv, mul_inv_rev, pow_succ] at hΓ ⊢
  simp only [Nat.cast_add, Nat.cast_one] at h₁ h₂
  rw [h₁, h₂, hΓ]
  have hc := mul_inv_cancel₀ hn
  linear_combination (w ^ n * w * (n.factorial : ℂ)⁻¹ *
    (Complex.Gamma (b + ((n : ℂ) + 1) + 1))⁻¹) * hc

set_option maxHeartbeats 1400000 in
theorem regularized01_contiguous (b w : ℂ) :
    Complex.regularizedHGFun 0 {b} w = b * Complex.regularizedHGFun 0 {b + 1} w +
      w * Complex.regularizedHGFun 0 {b + 2} w := by
  simp_rw [regularized01_eq_tsum]
  have hs := summable_regularized01Term b w
  have hs₁ := summable_regularized01Term (b + 1) w
  have hs₂ := summable_regularized01Term (b + 2) w
  have he (c : ℂ) : (∑' n : ℕ, regularized01Term c w n) = regularized01Term c w 0 +
      ∑' n : ℕ, regularized01Term c w (n + 1) := by
    simpa only [Finset.sum_range_one] using ((summable_regularized01Term c w).sum_add_tsum_nat_add 1).symm
  rw [he b, he (b + 1)]
  have hterms : (fun n : ℕ => regularized01Term b w (n + 1)) =
      fun n : ℕ => b * regularized01Term (b + 1) w (n + 1) + w * regularized01Term (b + 2) w n :=
    funext (regularized01Term_contiguous b w)
  rw [hterms]
  have hs₁shift : Summable (fun n : ℕ => regularized01Term (b + 1) w (n + 1)) :=
    hs₁.comp_injective Nat.succ_injective
  rw [(hs₁shift.mul_left b).tsum_add (hs₂.mul_left w),
    tsum_mul_left, tsum_mul_left, regularized01Term_zero, regularized01Term_zero,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one b]
  ring

set_option maxHeartbeats 1400000 in
theorem nAtiveJ_order_recurrence (ν x : ℂ) (hx : x ≠ 0) :
    Complex.besselJ ν x = (2 * (ν + 1) / x) * Complex.besselJ (ν + 1) x -
      Complex.besselJ (ν + 2) x := by
  have hb : x / 2 ≠ 0 := div_ne_zero hx (by norm_num)
  have hp₁ : (x / 2) ^ (ν + 1) = (x / 2) ^ ν * (x / 2) := by
    rw [Complex.cpow_add _ _ hb, Complex.cpow_one]
  have hp₂ : (x / 2) ^ (ν + 2) = (x / 2) ^ ν * (x / 2) ^ 2 := by
    rw [Complex.cpow_add _ _ hb, Complex.cpow_ofNat]
  simp only [Complex.besselJ]
  rw [regularized01_contiguous (ν + 1) (-(x / 2) ^ 2), hp₁, hp₂]
  have h₂ : ν + 1 + 2 = ν + 2 + 1 := by ring
  rw [h₂]
  field_simp
  <;> ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignOrderAnalytic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open Set BesselTransform
open scoped Topology


set_option maxHeartbeats 1400000 in
lemma differentiableAt_nAtiveJ_order_lower {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) (N : ℕ) :
    ∀ ν : ℂ, -(N : ℝ) - 1 / 4 < ν.re → DifferentiableAt ℂ (fun z : ℂ => Complex.besselJ z x) ν := by
  induction N with
  | zero =>
    intro ν hν
    exact (hasDerivAt_nAtive_besselJ_order_strip hx hx' (by simpa only [Nat.cast_zero, neg_zero, zero_sub] using hν)).differentiableAt
  | succ N ih =>
    intro ν hν
    have hν1 : -(N : ℝ) - 1 / 4 < (ν + 1).re := by
      simp only [Complex.add_re, Complex.one_re]
      push_cast at hν
      linarith
    have hν2 : -(N : ℝ) - 1 / 4 < (ν + 2).re := by
      change -(N : ℝ) - 1 / 4 < ν.re + 2
      push_cast at hν
      linarith
    have hd1 := (ih (ν + 1) hν1).comp ν (differentiableAt_id.add_const (1 : ℂ))
    have hd2 := (ih (ν + 2) hν2).comp ν (differentiableAt_id.add_const (2 : ℂ))
    have hc : DifferentiableAt ℂ (fun z : ℂ => 2 * (z + 1) / (x : ℂ)) ν := by fun_prop
    have he : (fun z : ℂ => Complex.besselJ z x) =
        fun z : ℂ => (2 * (z + 1) / (x : ℂ)) * Complex.besselJ (z + 1) x - Complex.besselJ (z + 2) x := by
      funext z
      exact nAtiveJ_order_recurrence z x (Complex.ofReal_ne_zero.mpr hx.ne')
    rw [he]
    exact (hc.mul hd1).sub hd2

set_option maxHeartbeats 1400000 in
theorem differentiable_nAtiveJ_order {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    Differentiable ℂ (fun ν : ℂ => Complex.besselJ ν x) := by
  intro ν
  obtain ⟨N, hN⟩ := exists_nat_gt (-ν.re)
  exact differentiableAt_nAtiveJ_order_lower hx hx' N ν (by linarith)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignResidues.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 1600000 in
def holomorphicPole (k : ℕ) : ℂ := ((2 * k + 1 : ℕ) : ℂ) * Complex.I / 2

set_option maxHeartbeats 1600000 in
def normalizedSameSignKernel (t : ℂ) (x : ℝ) : ℂ :=
  (Real.pi : ℂ) / (Complex.I * Complex.sinh (2 * (Real.pi : ℂ) * t)) *
    (Complex.besselJ (2 * Complex.I * t) x - Complex.besselJ (-2 * Complex.I * t) x)

set_option maxHeartbeats 1600000 in
lemma normalizedSameSignKernel_eq {t : ℂ} (ht : t ≠ 0)
    (hs : Complex.sinh ((Real.pi : ℂ) * t) ≠ 0)
    (hc : Complex.cosh ((Real.pi : ℂ) * t) ≠ 0) (x : ℝ) :
    normalizedSameSignKernel t x = sameSignKernel t x / Complex.cosh ((Real.pi : ℂ) * t) := by
  rw [normalizedSameSignKernel, sameSignKernel, ite_eq_right ht,
    show 2 * (Real.pi : ℂ) * t = 2 * ((Real.pi : ℂ) * t) by ring, Complex.sinh_two_mul]
  field_simp
  <;> ring

set_option maxHeartbeats 1600000 in
lemma holomorphicPole_argument (k : ℕ) :
    2 * (Real.pi : ℂ) * holomorphicPole k = ((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I := by
  unfold holomorphicPole
  ring

set_option maxHeartbeats 1600000 in
lemma sinh_holomorphicPole (k : ℕ) : Complex.sinh (2 * (Real.pi : ℂ) * holomorphicPole k) = 0 := by
  rw [holomorphicPole_argument, Complex.sinh_mul_I, Complex.sin_nat_mul_pi, zero_mul]

set_option maxHeartbeats 1600000 in
lemma cosh_holomorphicPole (k : ℕ) : Complex.cosh (2 * (Real.pi : ℂ) * holomorphicPole k) = -1 := by
  rw [holomorphicPole_argument, Complex.cosh_mul_I]
  rw [show (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) = (((2 * k + 1 : ℕ) : ℝ) * Real.pi : ℝ) by push_cast; rfl,
    ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, Complex.ofReal_neg, Complex.ofReal_one]

set_option maxHeartbeats 1600000 in
lemma nAtiveJ_difference_holomorphicPole (k : ℕ) (x : ℝ) :
    Complex.besselJ (2 * Complex.I * holomorphicPole k) x -
      Complex.besselJ (-2 * Complex.I * holomorphicPole k) x =
        -2 * Complex.besselJ ((2 * k + 1 : ℕ) : ℂ) x := by
  have hp : 2 * Complex.I * holomorphicPole k = -((2 * k + 1 : ℕ) : ℂ) := by
    unfold holomorphicPole
    ring_nf
    simp [Complex.I_sq]
  have hm : -2 * Complex.I * holomorphicPole k = ((2 * k + 1 : ℕ) : ℂ) := by
    unfold holomorphicPole
    ring_nf
    simp [Complex.I_sq]
  rw [hp, hm]
  have hneg := Complex.besselJ_neg_int (2 * k + 1 : ℕ) (x : ℂ)
  simp only [Int.cast_natCast, zpow_natCast, pow_add, pow_mul, neg_one_sq, one_pow,
    pow_one, one_mul] at hneg
  rw [hneg]
  ring

set_option maxHeartbeats 1600000 in
lemma hasDerivAt_sinh_holomorphicPole (k : ℕ) :
    HasDerivAt (fun t : ℂ => Complex.sinh (2 * (Real.pi : ℂ) * t))
      (-2 * (Real.pi : ℂ)) (holomorphicPole k) := by
  have hh := (Complex.hasDerivAt_sinh (2 * (Real.pi : ℂ) * holomorphicPole k)).comp (holomorphicPole k)
    ((hasDerivAt_id (holomorphicPole k)).const_mul (2 * (Real.pi : ℂ)))
  simpa only [Function.comp_def, cosh_holomorphicPole, mul_one, neg_one_mul, neg_mul, one_mul] using hh

set_option maxHeartbeats 1600000 in
lemma tendsto_holomorphicPole_reciprocal (k : ℕ) :
    Tendsto (fun t : ℂ => (t - holomorphicPole k) / Complex.sinh (2 * (Real.pi : ℂ) * t))
      (𝓝[≠] (holomorphicPole k)) (𝓝 ((-2 * (Real.pi : ℂ))⁻¹)) := by
  have hh := (hasDerivAt_sinh_holomorphicPole k).tendsto_slope
  simp only [slope_fun_def_field, sinh_holomorphicPole, sub_zero] at hh
  have hn : -2 * (Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simpa only [inv_div] using hh.inv₀ hn

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignTestOrder.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform BesselSeries
open scoped Topology ContDiff


set_option maxHeartbeats 1800000 in
lemma norm_nAtiveJ_log_uniform {Y : ℝ} (g : LogTest Y) {ν : ℂ} {A B : ℝ}
    (hν : -(1 / 4 : ℝ) ≤ ν.re) (hA : ‖ν‖ ≤ A) (hB : ‖(Complex.Gamma (ν + 1))⁻¹‖ ≤ B)
    {u : ℝ} (hu : g.profile u ≠ 0) :
    ‖Complex.besselJ ν (Real.exp u)‖ ≤ 2 * B * Real.exp (A * |u - Real.log 2|) := by
  have hx := Real.exp_pos u
  have hx' := (g.window u hu).2.2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hR : ‖1 + R (Real.exp u) ν‖ ≤ 2 := by
    have hh := (norm_add_le (1 : ℂ) (R (Real.exp u) ν)).trans
      (add_le_add le_rfl (norm_R_le hx.le hx' hν))
    norm_num only [norm_one] at hh
    have hs := small_argument_sq hx.le hx'
    linarith
  have hp : ‖(((Real.exp u : ℝ) : ℂ) / 2) ^ ν‖ = Real.exp (ν.re * (u - Real.log 2)) := by
    rw [show ((Real.exp u : ℂ) / 2) = ((Real.exp u / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
      Real.log_div hx.ne' (by norm_num), Real.log_exp]
    congr 1
    ring
  have hexp : Real.exp (ν.re * (u - Real.log 2)) ≤ Real.exp (A * |u - Real.log 2|) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |ν.re * (u - Real.log 2)| := le_abs_self _
      _ = |ν.re| * |u - Real.log 2| := abs_mul _ _
      _ ≤ ‖ν‖ * |u - Real.log 2| := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm ν) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (abs_nonneg _)
  rw [besselJ_eq_orderJ hν, orderJ, norm_mul, norm_mul, hp]
  calc
    _ ≤ (Real.exp (A * |u - Real.log 2|) * B) * 2 :=
      mul_le_mul (mul_le_mul hexp hB (norm_nonneg _) (Real.exp_pos _).le) hR (norm_nonneg _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
lemma continuousAt_besselIntegral_order_strip {Y : ℝ} (g : LogTest Y) {ν₀ : ℂ}
    (hν₀ : -(1 / 4 : ℝ) < ν₀.re) : ContinuousAt (besselIntegral g) ν₀ := by
  let A := ‖ν₀‖ + 1
  let B := ‖(Complex.Gamma (ν₀ + 1))⁻¹‖ + 1
  have hi : ContinuousAt (fun ν : ℂ => ‖(Complex.Gamma (ν + 1))⁻¹‖) ν₀ :=
    ((Complex.differentiable_one_div_Gamma.continuous.comp (continuous_id.add_const 1)).norm).continuousAt
  have hb : ∀ᶠ ν : ℂ in 𝓝 ν₀, ‖(Complex.Gamma (ν + 1))⁻¹‖ ≤ B :=
    (hi.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ h => h.le)
  have ha : ∀ᶠ ν : ℂ in 𝓝 ν₀, ‖ν‖ ≤ A :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ h => h.le)
  have hre : ∀ᶠ ν : ℂ in 𝓝 ν₀, -(1 / 4 : ℝ) < ν.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hν₀
  unfold besselIntegral
  apply continuousAt_of_dominated
    (bound := fun u : ℝ => (2 * B * Real.exp (A * |u - Real.log 2|)) * ‖g.profile u‖)
  · exact Eventually.of_forall (fun ν => (besselIntegral_integrable g ν).aestronglyMeasurable)
  · filter_upwards [ha, hb, hre] with ν hνA hνB hνre
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_nAtiveJ_log_uniform g hνre.le hνA hνB hu) (norm_nonneg _)
  · have hg := g.smooth.continuous
    have hc : Continuous (fun u : ℝ => (2 * B * Real.exp (A * |u - Real.log 2|)) * ‖g.profile u‖) := by fun_prop
    exact hc.integrable_of_hasCompactSupport g.compact.norm.mul_left
  · apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero]
      exact continuousAt_const
    exact ((differentiable_nAtiveJ_order (Real.exp_pos u) (g.window u hu).2.2).continuous.continuousAt).mul continuousAt_const

set_option maxHeartbeats 1800000 in
def inversePhysicalLogTest {Y : ℝ} (g : LogTest Y) : LogTest Y where
  profile u := (Real.exp (-u) : ℂ) * g.profile u
  smooth := (Complex.ofRealCLM.contDiff.comp (contDiff_id.neg.exp)).mul g.smooth
  compact := g.compact.mul_left
  window u hu := g.window u (by intro h; exact hu (by simp only [h, mul_zero]))

set_option maxHeartbeats 1800000 in
lemma besselIntegral_order_recurrence {Y : ℝ} (g : LogTest Y) (ν : ℂ) :
    besselIntegral g ν = (2 * (ν + 1)) * besselIntegral (inversePhysicalLogTest g) (ν + 1) -
      besselIntegral g (ν + 2) := by
  unfold besselIntegral
  rw [← integral_const_mul, ← integral_sub
    ((besselIntegral_integrable (inversePhysicalLogTest g) (ν + 1)).const_mul (2 * (ν + 1)))
      (besselIntegral_integrable g (ν + 2))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [inversePhysicalLogTest]
  rw [nAtiveJ_order_recurrence ν (Real.exp u) (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    Real.exp_neg, Complex.ofReal_inv]
  simp only [div_eq_mul_inv]
  ring

set_option maxHeartbeats 1800000 in
lemma continuousAt_besselIntegral_order_lower (N : ℕ) :
    ∀ {Y : ℝ} (g : LogTest Y) (ν : ℂ), -(N : ℝ) - 1 / 4 < ν.re → ContinuousAt (besselIntegral g) ν := by
  induction N with
  | zero =>
    intro Y g ν hν
    exact continuousAt_besselIntegral_order_strip g (by simpa only [Nat.cast_zero, neg_zero, zero_sub] using hν)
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
    have hp := (ih (inversePhysicalLogTest g) (ν + 1) hν1).comp (f := fun z : ℂ => z + 1) (x := ν) (by fun_prop)
    have hm := (ih g (ν + 2) hν2).comp (f := fun z : ℂ => z + 2) (x := ν) (by fun_prop)
    have hc : ContinuousAt (fun z : ℂ => 2 * (z + 1)) ν := by fun_prop
    have he : besselIntegral g = fun z : ℂ => 2 * (z + 1) *
        besselIntegral (inversePhysicalLogTest g) (z + 1) - besselIntegral g (z + 2) :=
      funext (besselIntegral_order_recurrence g)
    rw [he]
    exact (hc.mul hp).sub hm

set_option maxHeartbeats 1800000 in
theorem continuous_besselIntegral_order {Y : ℝ} (g : LogTest Y) : Continuous (besselIntegral g) := by
  apply continuous_iff_continuousAt.mpr
  intro ν
  obtain ⟨N, hN⟩ := exists_nat_gt (-ν.re)
  exact continuousAt_besselIntegral_order_lower N g ν (by linarith)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/BesselSeries/GlobalNativeOrder.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open Set BesselTransform BesselSeries
open scoped Topology

lemma hasDerivAt_nAtiveJ_order_strip_all_argument {x : ℝ} {z : ℂ} (hx : 0 < x)
    (hz : -(1 / 4 : ℝ) < z.re) :
    HasDerivAt (fun w : ℂ => Complex.besselJ w x) (orderJDeriv x z) z := by
  have hbase : (x : ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') (by norm_num)
  have hp := (Complex.hasStrictDerivAt_const_cpow (x := (x : ℂ) / 2) (y := z) (Or.inl hbase)).hasDerivAt
  have hre : 0 < (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hΓ := (Complex.hasDerivAt_Gamma_of_re_pos hre).differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id z).add_const 1)
  have hΓ0 := Complex.Gamma_ne_zero_of_re_pos hre
  have hR : DifferentiableAt ℂ (R x) z := by
    apply (hasDerivAt_remainder_all_argument (w := -((x : ℂ) / 2) ^ 2) ?_).differentiableAt
    change -(1 / 2 : ℝ) < z.re
    linarith
  have hd : HasDerivAt (orderJ x) (orderJDeriv x z) z := by
    convert! ((hp.mul (hΓ.inv hΓ0)).mul (hR.hasDerivAt.const_add 1)) using 1
    simp only [orderJDeriv, gammaInverseDeriv, mul_one, Function.comp_apply, id_eq, Pi.mul_apply, Pi.inv_apply]
    ring
  apply hd.congr_of_eventuallyEq
  have hs : IsOpen {w : ℂ | -(1 / 4 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hs.mem_nhds hz] with w hw
  exact besselJ_eq_orderJ hw.le

lemma differentiableAt_nAtiveJ_order_lower_all_argument {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ∀ ν : ℂ, -(N : ℝ) - 1 / 4 < ν.re → DifferentiableAt ℂ (fun z : ℂ => Complex.besselJ z x) ν := by
  induction N with
  | zero =>
    intro ν hν
    exact (hasDerivAt_nAtiveJ_order_strip_all_argument hx
      (by simpa only [Nat.cast_zero, neg_zero, zero_sub] using hν)).differentiableAt
  | succ N ih =>
    intro ν hν
    have hν1 : -(N : ℝ) - 1 / 4 < (ν + 1).re := by
      simp only [Complex.add_re, Complex.one_re]
      push_cast at hν
      linarith
    have hν2 : -(N : ℝ) - 1 / 4 < (ν + 2).re := by
      change -(N : ℝ) - 1 / 4 < ν.re + 2
      push_cast at hν
      linarith
    have hd1 := (ih (ν + 1) hν1).comp ν (differentiableAt_id.add_const (1 : ℂ))
    have hd2 := (ih (ν + 2) hν2).comp ν (differentiableAt_id.add_const (2 : ℂ))
    have hc : DifferentiableAt ℂ (fun z : ℂ => 2 * (z + 1) / (x : ℂ)) ν := by fun_prop
    have he : (fun z : ℂ => Complex.besselJ z x) =
        fun z : ℂ => (2 * (z + 1) / (x : ℂ)) * Complex.besselJ (z + 1) x - Complex.besselJ (z + 2) x := by
      funext z
      exact nAtiveJ_order_recurrence z x (Complex.ofReal_ne_zero.mpr hx.ne')
    rw [he]
    exact (hc.mul hd1).sub hd2

theorem differentiable_nAtiveJ_order_pos {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun ν : ℂ => Complex.besselJ ν (x : ℂ)) := by
  intro ν
  obtain ⟨N, hN⟩ := exists_nat_gt (-ν.re)
  exact differentiableAt_nAtiveJ_order_lower_all_argument hx N ν (by linarith)

end
end Erdos287.KuznetsovRadial
end

