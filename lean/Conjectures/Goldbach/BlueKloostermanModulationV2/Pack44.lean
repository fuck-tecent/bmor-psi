import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack43

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 44 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/SameSignCosineSchwartz.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ContDiff


set_option maxHeartbeats 400000 in
def cosinePhysicalScale : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
    (Units.mk0 ((2 * Real.pi)⁻¹) (inv_ne_zero (by positivity)))

set_option maxHeartbeats 400000 in
lemma cosinePhysicalScale_apply (q : ℝ) : cosinePhysicalScale q = q / (2 * Real.pi) := by
  change (2 * Real.pi)⁻¹ * q = q / (2 * Real.pi)
  ring

set_option maxHeartbeats 400000 in
def physicalCosineSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  (1 / 2 : ℂ) • (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ cosinePhysicalScale
    (𝓕 (realAxisSchwartz (radialHankelSchwartz g hY))))

set_option maxHeartbeats 400000 in
theorem physicalCosineSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (q : ℝ) :
    physicalCosineSchwartz g hY q = physicalCosineSource g q := by
  change (1 / 2 : ℂ) * (𝓕 (realAxisSchwartz (radialHankelSchwartz g hY)) : SchwartzMap ℝ ℂ)
    (cosinePhysicalScale q) = _
  rw [cosinePhysicalScale_apply, realAxis_radialSource_fourier,
    show 2 * Real.pi * (q / (2 * Real.pi)) = q by field_simp]
  ring

set_option maxHeartbeats 400000 in
theorem physicalCosineSource_contDiff {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    ContDiff ℝ ∞ (physicalCosineSource g) := by
  have he : (physicalCosineSchwartz g hY : ℝ → ℂ) = physicalCosineSource g :=
    funext (physicalCosineSchwartz_apply g hY)
  rw [← he]
  exact (physicalCosineSchwartz g hY).smooth ⊤

set_option maxHeartbeats 400000 in
theorem integrable_physicalCosineSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Integrable (physicalCosineSource g) := by
  have he : (physicalCosineSchwartz g hY : ℝ → ℂ) = physicalCosineSource g :=
    funext (physicalCosineSchwartz_apply g hY)
  rw [← he]
  exact (physicalCosineSchwartz g hY).integrable

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignAbelDerivative.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 700000 in
def realSchwartzQuadraticBudget (F : SchwartzMap ℝ ℂ) : ℝ :=
  (SchwartzMap.seminorm ℂ 0 0) F + (SchwartzMap.seminorm ℂ 2 0) F

set_option maxHeartbeats 700000 in
lemma norm_realSchwartz_quadratic_le (F : SchwartzMap ℝ ℂ) (r : ℝ) :
    ‖F r‖ ≤ realSchwartzQuadraticBudget F / (1 + r ^ 2) := by
  have h0 := SchwartzMap.norm_le_seminorm ℂ F r
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 2 r
  simp only [Real.norm_eq_abs, sq_abs] at h2
  apply (le_div_iff₀ (by positivity : 0 < 1 + r ^ 2)).mpr
  unfold realSchwartzQuadraticBudget
  nlinarith

set_option maxHeartbeats 700000 in
def physicalCosineDerivativeSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  SchwartzMap.derivCLM ℂ ℂ (physicalCosineSchwartz g hY)

set_option maxHeartbeats 700000 in
lemma physicalCosineDerivativeSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (r : ℝ) :
    physicalCosineDerivativeSchwartz g hY r = deriv (physicalCosineSource g) r := by
  rw [physicalCosineDerivativeSchwartz, SchwartzMap.derivCLM_apply,
    show (physicalCosineSchwartz g hY : ℝ → ℂ) = physicalCosineSource g from
      funext (physicalCosineSchwartz_apply g hY)]

set_option maxHeartbeats 700000 in
def abelRowSourceDerivative {Y : ℝ} (g : LogTest Y) (q t : ℝ) : ℂ :=
  (q / Real.sqrt (q ^ 2 + t ^ 2)) • deriv (physicalCosineSource g) (Real.sqrt (q ^ 2 + t ^ 2))

set_option maxHeartbeats 700000 in
lemma hasDerivAt_abelRowSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    HasDerivAt (fun r : ℝ => physicalCosineSource g (Real.sqrt (r ^ 2 + t ^ 2)))
      (abelRowSourceDerivative g q t) q := by
  have ha : 0 < q ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hd := (((hasDerivAt_id q).pow 2).add_const (t ^ 2)).sqrt ha.ne'
  have hd' : HasDerivAt (fun r : ℝ => Real.sqrt (r ^ 2 + t ^ 2)) (q / Real.sqrt (q ^ 2 + t ^ 2)) q := by
    convert! hd using 1
    simp only [id_eq, Pi.pow_apply, pow_one, mul_one]
    ring
  have hF := ((physicalCosineSource_contDiff g hY).differentiable (by simp) (Real.sqrt (q ^ 2 + t ^ 2))).hasDerivAt
  exact hF.scomp q hd'

set_option maxHeartbeats 700000 in
lemma norm_abelRowSourceDerivative_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    ‖abelRowSourceDerivative g q t‖ ≤
      realSchwartzQuadraticBudget (physicalCosineDerivativeSchwartz g hY) / (1 + t ^ 2) := by
  let r := Real.sqrt (q ^ 2 + t ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])
  have hsq : r ^ 2 = q ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hqr : q ≤ r := by nlinarith [Real.sqrt_nonneg (q ^ 2 + t ^ 2)]
  have hrat : |q / r| ≤ 1 := by
    rw [abs_of_pos (div_pos hq hr)]
    exact (div_le_one hr).mpr hqr
  have hB : 0 ≤ realSchwartzQuadraticBudget (physicalCosineDerivativeSchwartz g hY) :=
    (add_nonneg) (apply_nonneg _ _) (apply_nonneg _ _)
  rw [abelRowSourceDerivative, norm_smul, Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) hrat).trans
  rw [← physicalCosineDerivativeSchwartz_apply g hY]
  apply (norm_realSchwartz_quadratic_le _ r).trans
  exact div_le_div_of_nonneg_left hB (by positivity) (by nlinarith [sq_nonneg q])

set_option maxHeartbeats 700000 in
theorem hasDerivAt_twiceAbelSource_integral {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 < q) :
    Integrable (abelRowSourceDerivative g q) ∧
      HasDerivAt (twiceAbelSource g) (∫ t : ℝ, abelRowSourceDerivative g q t) q := by
  let a : ℝ := (q - 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hn : Metric.closedBall q a ∈ 𝓝 q := Metric.closedBall_mem_nhds q ha
  have hpos : ∀ r ∈ Metric.closedBall q a, 0 < r := by
    intro r hr
    have hh : |r - q| ≤ a := by simpa only [Metric.mem_closedBall, Real.dist_eq] using hr
    dsimp only [a] at hh
    linarith [(abs_le.mp hh).1]
  have hb : ∀ᵐ t : ℝ, ∀ r ∈ Metric.closedBall q a,
      ‖abelRowSourceDerivative g r t‖ ≤
        realSchwartzQuadraticBudget (physicalCosineDerivativeSchwartz g hY) * (1 + t ^ 2)⁻¹ := by
    exact Eventually.of_forall (fun t r hr => by
      simpa only [div_eq_mul_inv] using norm_abelRowSourceDerivative_le g hY (hpos r hr) t)
  have hm : ∀ r : ℝ, AEStronglyMeasurable (fun t : ℝ => physicalCosineSource g (Real.sqrt (r ^ 2 + t ^ 2))) := by
    intro r
    exact ((physicalCosineSource_contDiff g hY).continuous.comp (by fun_prop)).aestronglyMeasurable
  have hdm : AEStronglyMeasurable (abelRowSourceDerivative g q) := by
    have hc : Continuous (abelRowSourceDerivative g q) := by
      unfold abelRowSourceDerivative
      have hd : Continuous (deriv (physicalCosineSource g)) := by
        rw [← show (physicalCosineDerivativeSchwartz g hY : ℝ → ℂ) = deriv (physicalCosineSource g) from
          funext (physicalCosineDerivativeSchwartz_apply g hY)]
        exact (physicalCosineDerivativeSchwartz g hY).continuous
      have hn : ∀ t : ℝ, Real.sqrt (q ^ 2 + t ^ 2) ≠ 0 := by
        intro t
        exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t] : 0 < q ^ 2 + t ^ 2)).ne'
      exact (continuous_const.div (by fun_prop) hn).smul (hd.comp (by fun_prop))
    exact hc.aestronglyMeasurable
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hn (Eventually.of_forall hm)
    (integrable_twiceAbelSource g hY hq.le) hdm hb
    (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall (fun t r hr => hasDerivAt_abelRowSource g hY (hpos r hr) t))

set_option maxHeartbeats 700000 in
theorem hankelSourceTransform_abel_derivative_integral {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    -(Real.pi : ℂ) * (q : ℂ) * hankelSourceTransform g q = ∫ t : ℝ, abelRowSourceDerivative g q t :=
  (hasDerivAt_twiceAbelSource g hY hq).unique (hasDerivAt_twiceAbelSource_integral g hY hq).2

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignAbelClassical.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 600000 in
def abelSourceInverseDensity {Y : ℝ} (g : LogTest Y) (q t : ℝ) : ℂ :=
  (1 / Real.sqrt (q ^ 2 + t ^ 2)) • deriv (physicalCosineSource g) (Real.sqrt (q ^ 2 + t ^ 2))

set_option maxHeartbeats 600000 in
lemma abelRowSourceDerivative_eq_inverseDensity {Y : ℝ} (g : LogTest Y) (q t : ℝ) :
    abelRowSourceDerivative g q t = q • abelSourceInverseDensity g q t := by
  rw [abelRowSourceDerivative, abelSourceInverseDensity, smul_smul]
  congr 1
  ring

set_option maxHeartbeats 600000 in
theorem integrable_abelSourceInverseDensity {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) : Integrable (abelSourceInverseDensity g q) := by
  have hq0 : q ≠ 0 := (lt_trans zero_lt_one hq).ne'
  have hi := (hasDerivAt_twiceAbelSource_integral g hY hq).1.smul (1 / q : ℝ)
  apply hi.congr
  exact Eventually.of_forall (fun t => by
    dsimp only [Pi.smul_apply]
    rw [abelRowSourceDerivative_eq_inverseDensity, smul_smul]
    simp only [one_div, inv_mul_cancel₀ hq0, one_smul])

set_option maxHeartbeats 600000 in
theorem hankelSourceTransform_inverseDerivativeWhole {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    hankelSourceTransform g q = -(1 / Real.pi : ℂ) * ∫ t : ℝ, abelSourceInverseDensity g q t := by
  have hh := hankelSourceTransform_abel_derivative_integral g hY hq
  have he : abelRowSourceDerivative g q = fun t : ℝ => q • abelSourceInverseDensity g q t :=
    funext (abelRowSourceDerivative_eq_inverseDensity g q)
  rw [he, integral_smul, Complex.real_smul] at hh
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hq).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul := congrArg (fun z : ℂ => -(1 / ((Real.pi : ℂ) * (q : ℂ))) * z) hh
  convert! hmul using 1 <;> field_simp <;> ring

set_option maxHeartbeats 600000 in
lemma abelSourceInverseDensity_neg {Y : ℝ} (g : LogTest Y) (q t : ℝ) :
    abelSourceInverseDensity g q (-t) = abelSourceInverseDensity g q t := by
  simp only [abelSourceInverseDensity, neg_sq]

set_option maxHeartbeats 600000 in
lemma integral_abelSourceInverseDensity_positive {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    (∫ t : ℝ, abelSourceInverseDensity g q t) = 2 * ∫ t : ℝ in Ioi 0, abelSourceInverseDensity g q t := by
  have hi := integrable_abelSourceInverseDensity g hY hq
  have hn : (∫ t : ℝ in Ioi 0, abelSourceInverseDensity g q (-t)) =
      ∫ t : ℝ in Iic 0, abelSourceInverseDensity g q t := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 (abelSourceInverseDensity g q)
  simp only [abelSourceInverseDensity_neg] at hn
  have hh := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  rw [← hn] at hh
  linear_combination -hh

set_option maxHeartbeats 600000 in
lemma integral_abelSourceInverseDensity_change {Y : ℝ} (g : LogTest Y) {q : ℝ} (hq : 0 < q) :
    (∫ t : ℝ in Ioi 0, abelSourceInverseDensity g q t) =
      ∫ s : ℝ in Ioi q, (1 / Real.sqrt (s ^ 2 - q ^ 2)) • deriv (physicalCosineSource g) s := by
  have hh := integral_abelSquareRadius hq (fun s : ℝ => (1 / s) • deriv (physicalCosineSource g) s)
  calc
    _ = ∫ s : ℝ in Ioi q, (s / abelSquareRadius q s) • ((1 / s) • deriv (physicalCosineSource g) s) := hh
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      rw [smul_smul]
      congr 1
      have hs0 : s ≠ 0 := (hq.trans hs).ne'
      have hrad : abelSquareRadius q s ≠ 0 := (abelSquareRadius_pos hq hs).ne'
      change (s / abelSquareRadius q s) * (1 / s) = 1 / abelSquareRadius q s
      field_simp

set_option maxHeartbeats 600000 in
theorem hankelSourceTransform_classical_abel_inverse {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    hankelSourceTransform g q = -(2 / Real.pi : ℂ) *
      ∫ s : ℝ in Ioi q, (1 / Real.sqrt (s ^ 2 - q ^ 2)) • deriv (physicalCosineSource g) s := by
  rw [hankelSourceTransform_inverseDerivativeWhole g hY hq,
    integral_abelSourceInverseDensity_positive g hY hq,
    integral_abelSourceInverseDensity_change g (lt_trans zero_lt_one hq)]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignAbelBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 600000 in
def schwartzAbelRow (F : SchwartzMap ℝ ℂ) (q t : ℝ) : ℂ :=
  (1 / Real.sqrt (q ^ 2 + t ^ 2)) • F (Real.sqrt (q ^ 2 + t ^ 2))

set_option maxHeartbeats 600000 in
def schwartzAbelBudget (F : SchwartzMap ℝ ℂ) : ℝ :=
  (SchwartzMap.seminorm ℂ 4 0) F * ∫ t : ℝ, (1 + t ^ 2)⁻¹

set_option maxHeartbeats 600000 in
lemma schwartzAbelBudget_nonneg (F : SchwartzMap ℝ ℂ) : 0 ≤ schwartzAbelBudget F :=
  mul_nonneg (apply_nonneg _ _) (integral_nonneg (fun t => by positivity))

set_option maxHeartbeats 600000 in
lemma continuous_schwartzAbelRow (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 0 < q) :
    Continuous (schwartzAbelRow F q) := by
  have hn : ∀ t : ℝ, Real.sqrt (q ^ 2 + t ^ 2) ≠ 0 := by
    intro t
    exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t] : 0 < q ^ 2 + t ^ 2)).ne'
  exact (continuous_const.div (by fun_prop) hn).smul (F.continuous.comp (by fun_prop))

set_option maxHeartbeats 600000 in
lemma norm_schwartzAbelRow_le (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) (t : ℝ) :
    ‖schwartzAbelRow F q t‖ ≤
      ((SchwartzMap.seminorm ℂ 4 0) F / q ^ 3) * (1 + t ^ 2)⁻¹ := by
  let r := Real.sqrt (q ^ 2 + t ^ 2)
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])
  have hrs : r ^ 2 = q ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hqr : q ≤ r := by nlinarith [Real.sqrt_nonneg (q ^ 2 + t ^ 2)]
  have hp3 : q ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hq0.le hqr 3
  have hp : q ^ 3 * (1 + t ^ 2) ≤ r ^ 5 := by
    calc
      _ ≤ r ^ 3 * (1 + t ^ 2) := mul_le_mul_of_nonneg_right hp3 (by positivity)
      _ ≤ r ^ 3 * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith : 1 + t ^ 2 ≤ r ^ 2) (by positivity)
      _ = _ := by ring
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 4 r
  rw [Real.norm_eq_abs, abs_of_pos hr] at hs
  have hn : ‖schwartzAbelRow F q t‖ = ‖F r‖ / r := by
    rw [schwartzAbelRow, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr)]
    change (1 / r) * ‖F r‖ = ‖F r‖ / r
    ring
  rw [hn, ← div_eq_mul_inv, div_div]
  apply (div_le_div_iff₀ hr (mul_pos (pow_pos hq0 3) (by positivity))).mpr
  calc
    _ ≤ ‖F r‖ * r ^ 5 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = (r ^ 4 * ‖F r‖) * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hr.le

set_option maxHeartbeats 600000 in
theorem integrable_schwartzAbelRow (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (schwartzAbelRow F q) := by
  exact (integrable_inv_one_add_sq.const_mul _).mono'
    (continuous_schwartzAbelRow F (lt_of_lt_of_le zero_lt_one hq)).aestronglyMeasurable
    (Eventually.of_forall (norm_schwartzAbelRow_le F hq))

set_option maxHeartbeats 600000 in
theorem integral_norm_schwartzAbelRow_le (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    (∫ t : ℝ, ‖schwartzAbelRow F q t‖) ≤ schwartzAbelBudget F / q ^ 3 := by
  calc
    _ ≤ ∫ t : ℝ, ((SchwartzMap.seminorm ℂ 4 0) F / q ^ 3) * (1 + t ^ 2)⁻¹ :=
      integral_mono (integrable_schwartzAbelRow F hq).norm
        (integrable_inv_one_add_sq.const_mul _) (norm_schwartzAbelRow_le F hq)
    _ = _ := by rw [integral_const_mul, schwartzAbelBudget]; ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignAbelGreen.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


set_option maxHeartbeats 600000 in
def abelGreenPrimitive (s t r : ℝ) : ℝ :=
  -Real.log (Real.sqrt (s ^ 2 - r ^ 2) + Real.sqrt (t ^ 2 - r ^ 2))

set_option maxHeartbeats 600000 in
def abelGreenIntegrand (s t r : ℝ) : ℝ :=
  r / (Real.sqrt (s ^ 2 - r ^ 2) * Real.sqrt (t ^ 2 - r ^ 2))

set_option maxHeartbeats 600000 in
def abelGreenIntegral (s t : ℝ) : ℝ := ∫ r : ℝ in Ioc 1 t, abelGreenIntegrand s t r

set_option maxHeartbeats 600000 in
lemma hasDerivAt_sqrt_square_difference {c r : ℝ} (hc : 0 < c ^ 2 - r ^ 2) :
    HasDerivAt (fun x : ℝ => Real.sqrt (c ^ 2 - x ^ 2)) (-r / Real.sqrt (c ^ 2 - r ^ 2)) r := by
  have hh := (((hasDerivAt_id r).pow 2).const_sub (c ^ 2)).sqrt hc.ne'
  convert! hh using 1
  simp only [id_eq, Pi.pow_apply, pow_one, mul_one]
  ring

set_option maxHeartbeats 600000 in
lemma abelGreenPrimitive_continuousOn {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    ContinuousOn (abelGreenPrimitive s t) (Icc 1 t) := by
  have hc : Continuous (fun r : ℝ => Real.sqrt (s ^ 2 - r ^ 2) + Real.sqrt (t ^ 2 - r ^ 2)) := by fun_prop
  have hn : ∀ r ∈ Icc 1 t, Real.sqrt (s ^ 2 - r ^ 2) + Real.sqrt (t ^ 2 - r ^ 2) ≠ 0 := by
    intro r hr
    have harg : 0 < s ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    exact ne_of_gt (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr harg) (Real.sqrt_nonneg _))
  exact (hc.continuousOn.log hn).neg

set_option maxHeartbeats 600000 in
lemma hasDerivAt_abelGreenPrimitive {s t r : ℝ} (ht : 1 < t) (hst : t < s) (hr : r ∈ Ioo 1 t) :
    HasDerivAt (abelGreenPrimitive s t) (abelGreenIntegrand s t r) r := by
  have ha : 0 < s ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hb : 0 < t ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hA : 0 < Real.sqrt (s ^ 2 - r ^ 2) := Real.sqrt_pos.mpr ha
  have hB : 0 < Real.sqrt (t ^ 2 - r ^ 2) := Real.sqrt_pos.mpr hb
  have hh := ((hasDerivAt_sqrt_square_difference ha).add (hasDerivAt_sqrt_square_difference hb)).log
    (add_pos hA hB).ne' |>.neg
  simp only [Pi.add_apply, Pi.neg_apply] at hh
  convert! hh using 1
  simp only [abelGreenIntegrand]
  field_simp [hA.ne', hB.ne', (add_pos hA hB).ne']
  <;> ring

set_option maxHeartbeats 600000 in
theorem integrable_abelGreenIntegrand {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    IntegrableOn (abelGreenIntegrand s t) (Ioc 1 t) := by
  apply intervalIntegral.integrableOn_deriv_of_nonneg (abelGreenPrimitive_continuousOn ht hst)
    (fun r hr => hasDerivAt_abelGreenPrimitive ht hst hr)
  intro r hr
  unfold abelGreenIntegrand
  have hrp : 0 ≤ r := by linarith [hr.1]
  positivity

set_option maxHeartbeats 600000 in
theorem abelGreenIntegral_eq_log {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    abelGreenIntegral s t =
      Real.log ((Real.sqrt (s ^ 2 - 1) + Real.sqrt (t ^ 2 - 1)) / Real.sqrt (s ^ 2 - t ^ 2)) := by
  have hint : IntervalIntegrable (abelGreenIntegrand s t) volume 1 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (integrable_abelGreenIntegrand ht hst)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
    (abelGreenPrimitive_continuousOn ht hst) (fun r hr => hasDerivAt_abelGreenPrimitive ht hst hr) hint
  rw [intervalIntegral.integral_of_le ht.le] at hh
  change abelGreenIntegral s t = abelGreenPrimitive s t t - abelGreenPrimitive s t 1 at hh
  rw [hh]
  have hsum : 0 < Real.sqrt (s ^ 2 - 1) + Real.sqrt (t ^ 2 - 1) := by
    have hs : 0 < s ^ 2 - 1 := by nlinarith
    exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hs) (Real.sqrt_nonneg _)
  have hd : 0 < Real.sqrt (s ^ 2 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [Real.log_div hsum.ne' hd.ne']
  simp only [abelGreenPrimitive, sub_self, Real.sqrt_zero, add_zero, one_pow]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignHyperbolicGreen.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


set_option maxHeartbeats 700000 in
def logTanhKernel (u : ℝ) : ℝ := Real.log |Real.tanh (u / 2)|

set_option maxHeartbeats 700000 in
lemma logTanhKernel_neg (u : ℝ) : logTanhKernel (-u) = logTanhKernel u := by
  simp only [logTanhKernel, neg_div, Real.tanh_neg, abs_neg]

set_option maxHeartbeats 700000 in
def symmetricAbelGreen (s t : ℝ) : ℝ :=
  ∫ r : ℝ in Ioc 1 (min s t), abelGreenIntegrand s t r

set_option maxHeartbeats 700000 in
lemma symmetricAbelGreen_comm (s t : ℝ) : symmetricAbelGreen s t = symmetricAbelGreen t s := by
  unfold symmetricAbelGreen
  rw [min_comm]
  apply integral_congr_ae
  exact Eventually.of_forall (fun r => by dsimp only [abelGreenIntegrand]; rw [mul_comm])

set_option maxHeartbeats 700000 in
lemma abelGreen_hyperbolic_ordered {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    abelGreenIntegral (Real.cosh u) (Real.cosh v) =
      (1 / 2 : ℝ) * (logTanhKernel (u + v) - logTanhKernel (u - v)) := by
  have hu : 0 < u := hv.trans hvu
  let a : ℝ := (u + v) / 2
  let b : ℝ := (u - v) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hSa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hSb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hTa : 0 < Real.tanh a := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hSa (Real.cosh_pos a)
  have hTb : 0 < Real.tanh b := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hSb (Real.cosh_pos b)
  have hsum : Real.sinh u + Real.sinh v = 2 * Real.sinh a * Real.cosh b := by
    rw [show u = a + b by dsimp [a, b]; ring, show v = a - b by dsimp [a, b]; ring,
      Real.sinh_add, Real.sinh_sub]
    ring
  have hdiff : Real.sinh u - Real.sinh v = 2 * Real.cosh a * Real.sinh b := by
    rw [show u = a + b by dsimp [a, b]; ring, show v = a - b by dsimp [a, b]; ring,
      Real.sinh_add, Real.sinh_sub]
    ring
  have hd : Real.cosh u ^ 2 - Real.cosh v ^ 2 =
      4 * Real.sinh a * Real.cosh a * Real.sinh b * Real.cosh b := by
    calc
      _ = Real.sinh u ^ 2 - Real.sinh v ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_sq_sub_sinh_sq v]
      _ = (Real.sinh u + Real.sinh v) * (Real.sinh u - Real.sinh v) := by ring
      _ = _ := by rw [hsum, hdiff]; ring
  have hdp : 0 < Real.cosh u ^ 2 - Real.cosh v ^ 2 := by rw [hd]; positivity
  have hRatio : ((Real.sinh u + Real.sinh v) / Real.sqrt (Real.cosh u ^ 2 - Real.cosh v ^ 2)) ^ 2 =
      Real.tanh a / Real.tanh b := by
    rw [div_pow, Real.sq_sqrt hdp.le, hsum, hd, Real.tanh_eq_sinh_div_cosh,
      Real.tanh_eq_sinh_div_cosh]
    field_simp [hSa.ne', hSb.ne', (Real.cosh_pos a).ne', (Real.cosh_pos b).ne']
    <;> ring
  have hlog : Real.log ((Real.sinh u + Real.sinh v) /
      Real.sqrt (Real.cosh u ^ 2 - Real.cosh v ^ 2)) =
        (1 / 2 : ℝ) * (Real.log (Real.tanh a) - Real.log (Real.tanh b)) := by
    calc
      _ = (1 / 2 : ℝ) * Real.log (((Real.sinh u + Real.sinh v) /
          Real.sqrt (Real.cosh u ^ 2 - Real.cosh v ^ 2)) ^ 2) := by rw [Real.log_pow]; ring
      _ = _ := by rw [hRatio, Real.log_div hTa.ne' hTb.ne']
  have hvc : 1 < Real.cosh v := Real.one_lt_cosh.mpr hv.ne'
  have huc : Real.cosh v < Real.cosh u := Real.cosh_lt_cosh.mpr (by
    simpa only [abs_of_pos hu, abs_of_pos hv] using hvu)
  rw [abelGreenIntegral_eq_log hvc huc]
  have hsU : Real.sqrt (Real.cosh u ^ 2 - 1) = Real.sinh u := by
    rw [show Real.cosh u ^ 2 - 1 = Real.sinh u ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq u],
      Real.sqrt_sq (Real.sinh_pos_iff.mpr hu).le]
  have hsV : Real.sqrt (Real.cosh v ^ 2 - 1) = Real.sinh v := by
    rw [show Real.cosh v ^ 2 - 1 = Real.sinh v ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq v],
      Real.sqrt_sq (Real.sinh_pos_iff.mpr hv).le]
  rw [hsU, hsV, hlog]
  simp only [logTanhKernel]
  change (1 / 2 : ℝ) * (Real.log (Real.tanh a) - Real.log (Real.tanh b)) =
    (1 / 2 : ℝ) * (Real.log |Real.tanh a| - Real.log |Real.tanh b|)
  rw [abs_of_pos hTa, abs_of_pos hTb]

set_option maxHeartbeats 700000 in
theorem symmetricAbelGreen_hyperbolic {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    symmetricAbelGreen (Real.cosh u) (Real.cosh v) =
      (1 / 2 : ℝ) * (logTanhKernel (u + v) - logTanhKernel (u - v)) := by
  have hordered {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
      symmetricAbelGreen (Real.cosh u) (Real.cosh v) =
        (1 / 2 : ℝ) * (logTanhKernel (u + v) - logTanhKernel (u - v)) := by
    have hu := hv.trans hvu
    have hc : Real.cosh v ≤ Real.cosh u := (Real.cosh_lt_cosh.mpr (by
      simpa only [abs_of_pos hu, abs_of_pos hv] using hvu)).le
    rw [symmetricAbelGreen, min_eq_right hc]
    exact abelGreen_hyperbolic_ordered hv hvu
  rcases lt_or_gt_of_ne huv with huv | hvu
  · rw [symmetricAbelGreen_comm, hordered hu huv]
    rw [add_comm v u, show v - u = -(u - v) by ring, logTanhKernel_neg]
  · exact hordered hv hvu

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignAbelEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 700000 in
def schwartzAbelKernel (F : SchwartzMap ℝ ℂ) (q s : ℝ) : ℂ :=
  (1 / Real.sqrt (s ^ 2 - q ^ 2)) • F s

set_option maxHeartbeats 700000 in
lemma schwartzAbelKernel_change (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 0 < q) :
    (fun s : ℝ => (s / abelSquareRadius q s) • ((1 / s) • F s))
      =ᵐ[volume.restrict (Ioi q)] schwartzAbelKernel F q := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [smul_smul]
  change ((s / abelSquareRadius q s) * (1 / s)) • F s = (1 / abelSquareRadius q s) • F s
  congr 1
  field_simp [(hq.trans hs).ne', (abelSquareRadius_pos hq hs).ne']

set_option maxHeartbeats 700000 in
theorem integrable_schwartzAbelKernel (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    IntegrableOn (schwartzAbelKernel F q) (Ioi q) := by
  have hh := (integrable_abelSquareRadius_iff (lt_of_lt_of_le zero_lt_one hq)
    (fun s : ℝ => (1 / s) • F s)).mp (integrable_schwartzAbelRow F hq).integrableOn
  exact hh.congr (schwartzAbelKernel_change F (lt_of_lt_of_le zero_lt_one hq))

set_option maxHeartbeats 700000 in
theorem integral_norm_schwartzAbelKernel (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 0 < q) :
    (∫ s : ℝ in Ioi q, ‖schwartzAbelKernel F q s‖) =
      ∫ t : ℝ in Ioi 0, ‖schwartzAbelRow F q t‖ := by
  have hh := integral_abelSquareRadius hq (fun s : ℝ => (1 / s) * ‖F s‖)
  have heL : (∫ t : ℝ in Ioi 0, ‖schwartzAbelRow F q t‖) =
      ∫ t : ℝ in Ioi 0, (1 / Real.sqrt (q ^ 2 + t ^ 2)) * ‖F (Real.sqrt (q ^ 2 + t ^ 2))‖ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only [schwartzAbelRow]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [heL, hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [schwartzAbelKernel]
  rw [norm_smul, Real.norm_eq_abs]
  change |1 / abelSquareRadius q s| * ‖F s‖ = _
  rw [abs_of_pos (one_div_pos.mpr (abelSquareRadius_pos hq hs))]
  change (1 / abelSquareRadius q s) * ‖F s‖ = (s / abelSquareRadius q s) * ((1 / s) * ‖F s‖)
  field_simp [(hq.trans hs).ne', (abelSquareRadius_pos hq hs).ne']

set_option maxHeartbeats 700000 in
theorem integral_norm_schwartzAbelKernel_le (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    (∫ s : ℝ in Ioi q, ‖schwartzAbelKernel F q s‖) ≤ schwartzAbelBudget F / q ^ 3 := by
  rw [integral_norm_schwartzAbelKernel F (lt_of_lt_of_le zero_lt_one hq)]
  exact (setIntegral_le_integral (integrable_schwartzAbelRow F hq).norm
    (Eventually.of_forall (fun t => norm_nonneg _))).trans (integral_norm_schwartzAbelRow_le F hq)

set_option maxHeartbeats 700000 in
def schwartzAbelIndicator (F : SchwartzMap ℝ ℂ) (q s : ℝ) : ℂ :=
  (Ioi q).indicator (schwartzAbelKernel F q) s

set_option maxHeartbeats 700000 in
lemma measurable_schwartzAbelIndicator (F : SchwartzMap ℝ ℂ) :
    Measurable (fun p : ℝ × ℝ => schwartzAbelIndicator F p.1 p.2) := by
  change Measurable (fun p : ℝ × ℝ => if p.1 < p.2 then schwartzAbelKernel F p.1 p.2 else 0)
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    ((measurable_const.div (Real.continuous_sqrt.measurable.comp (measurable_snd.pow_const 2 |>.sub
      (measurable_fst.pow_const 2)))).smul (F.continuous.measurable.comp measurable_snd)) measurable_const

set_option maxHeartbeats 700000 in
theorem integrable_schwartzAbelIndicator (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (schwartzAbelIndicator F q) :=
  (integrable_schwartzAbelKernel F hq).integrable_indicator measurableSet_Ioi

set_option maxHeartbeats 700000 in
def schwartzAbelEnergyKernel (F G : SchwartzMap ℝ ℂ) (p : ℝ × (ℝ × ℝ)) : ℂ :=
  (p.1 : ℂ) * (schwartzAbelIndicator F p.1 p.2.1 * conj (schwartzAbelIndicator G p.1 p.2.2))

set_option maxHeartbeats 700000 in
lemma schwartzAbelEnergyKernel_measurable (F G : SchwartzMap ℝ ℂ) :
    Measurable (schwartzAbelEnergyKernel F G) := by
  exact (Complex.measurable_ofReal.comp measurable_fst).mul
    (((measurable_schwartzAbelIndicator F).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (Complex.continuous_conj.measurable.comp ((measurable_schwartzAbelIndicator G).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))

set_option maxHeartbeats 700000 in
lemma integrable_schwartzAbelEnergyKernel_fiber (F G : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun p : ℝ × ℝ => schwartzAbelEnergyKernel F G (q, p)) (volume.prod volume) := by
  have hc := Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_schwartzAbelIndicator G hq)
  change Integrable (fun t : ℝ => Complex.conjCLE (schwartzAbelIndicator G q t)) at hc
  simp only [Complex.conjCLE_apply] at hc
  exact ((integrable_schwartzAbelIndicator F hq).mul_prod hc).const_mul (q : ℂ)

set_option maxHeartbeats 700000 in
lemma integral_norm_schwartzAbelEnergyKernel_fiber (F G : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    (∫ p : ℝ × ℝ, ‖schwartzAbelEnergyKernel F G (q, p)‖ ∂volume.prod volume) =
      q * ((∫ s : ℝ in Ioi q, ‖schwartzAbelKernel F q s‖) *
        ∫ t : ℝ in Ioi q, ‖schwartzAbelKernel G q t‖) := by
  simp only [schwartzAbelEnergyKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_of_lt_of_le zero_lt_one hq), Complex.norm_conj]
  rw [integral_const_mul, integral_prod_mul (fun s : ℝ => ‖schwartzAbelIndicator F q s‖)
    (fun t : ℝ => ‖schwartzAbelIndicator G q t‖)]
  simp only [schwartzAbelIndicator, norm_indicator_eq_indicator_norm, integral_indicator measurableSet_Ioi]

set_option maxHeartbeats 700000 in
theorem integral_norm_schwartzAbelEnergyKernel_fiber_le (F G : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    (∫ p : ℝ × ℝ, ‖schwartzAbelEnergyKernel F G (q, p)‖ ∂volume.prod volume) ≤
      (schwartzAbelBudget F * schwartzAbelBudget G) / q ^ 5 := by
  rw [integral_norm_schwartzAbelEnergyKernel_fiber F G hq]
  calc
    _ ≤ q * ((schwartzAbelBudget F / q ^ 3) * (schwartzAbelBudget G / q ^ 3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (integral_norm_schwartzAbelKernel_le F hq)
        (integral_norm_schwartzAbelKernel_le G hq) (integral_nonneg (fun _ => norm_nonneg _))
        (div_nonneg (schwartzAbelBudget_nonneg F) (by positivity))) (by positivity)
    _ = _ := by field_simp [(lt_of_lt_of_le zero_lt_one hq).ne'] <;> ring

set_option maxHeartbeats 700000 in
theorem integrable_schwartzAbelEnergyKernel (F G : SchwartzMap ℝ ℂ) :
    Integrable (schwartzAbelEnergyKernel F G)
      ((volume.restrict (Ioi (1 : ℝ))).prod (volume.prod volume)) := by
  have hm := (schwartzAbelEnergyKernel_measurable F G).aestronglyMeasurable
    (μ := (volume.restrict (Ioi (1 : ℝ))).prod (volume.prod volume))
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact integrable_schwartzAbelEnergyKernel_fiber F G hq.le
  · let C := schwartzAbelBudget F * schwartzAbelBudget G
    have hC : 0 ≤ C := mul_nonneg (schwartzAbelBudget_nonneg F) (schwartzAbelBudget_nonneg G)
    apply (integrable_inv_one_add_sq.integrableOn.const_mul (2 * C)).mono'
      hm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hpow : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ hq.le (by omega)
    have hpow' : 1 ≤ q ^ 5 := one_le_pow₀ hq.le
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun p => norm_nonneg _))]
    apply (integral_norm_schwartzAbelEnergyKernel_fiber_le F G hq.le).trans
    change C / q ^ 5 ≤ (2 * C) * (1 + q ^ 2)⁻¹
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (pow_pos hq0 5) (by positivity)).mpr
    nlinarith [mul_nonneg hC (show 0 ≤ 2 * q ^ 5 - (1 + q ^ 2) by linarith)]

set_option maxHeartbeats 700000 in
lemma integral_schwartzAbelEnergyKernel_fiber (F G : SchwartzMap ℝ ℂ) (q : ℝ) :
    (∫ p : ℝ × ℝ, schwartzAbelEnergyKernel F G (q, p) ∂volume.prod volume) =
      (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
        conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t)) := by
  rw [show (fun p : ℝ × ℝ => schwartzAbelEnergyKernel F G (q, p)) =
    fun p => (q : ℂ) * (schwartzAbelIndicator F q p.1 * conj (schwartzAbelIndicator G q p.2)) from rfl]
  rw [integral_const_mul, integral_prod_mul (schwartzAbelIndicator F q)
    (fun t : ℝ => conj (schwartzAbelIndicator G q t)), integral_conj]
  simp only [schwartzAbelIndicator, integral_indicator measurableSet_Ioi]

set_option maxHeartbeats 700000 in
theorem integral_schwartzAbelEnergyKernel (F G : SchwartzMap ℝ ℂ) :
    (∫ p : ℝ × (ℝ × ℝ), schwartzAbelEnergyKernel F G p
      ∂(volume.restrict (Ioi (1 : ℝ))).prod (volume.prod volume)) =
      ∫ q : ℝ in Ioi 1, (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
        conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t)) := by
  rw [integral_prod _ (integrable_schwartzAbelEnergyKernel F G)]
  simp_rw [integral_schwartzAbelEnergyKernel_fiber]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignGreenEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 700000 in
lemma schwartzAbelEnergyKernel_indicator (F G : SchwartzMap ℝ ℂ) (q s t : ℝ) :
    schwartzAbelEnergyKernel F G (q, (s, t)) =
      (Iio (min s t)).indicator (fun r : ℝ => (abelGreenIntegrand s t r : ℂ) *
        (F s * conj (G t))) q := by
  by_cases hs : q < s <;> by_cases ht : q < t
  · simp only [schwartzAbelEnergyKernel, schwartzAbelIndicator, indicator_apply,
      mem_Ioi, mem_Iio, lt_min_iff, hs, ht, and_self, ite_true]
    simp only [schwartzAbelKernel, abelGreenIntegrand, Complex.real_smul,
      map_mul, map_div₀, map_one, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_one]
    ring
  · simp [schwartzAbelEnergyKernel, schwartzAbelIndicator, hs, ht, lt_min_iff]
  · simp [schwartzAbelEnergyKernel, schwartzAbelIndicator, hs, ht, lt_min_iff]
  · simp [schwartzAbelEnergyKernel, schwartzAbelIndicator, hs, ht, lt_min_iff]

set_option maxHeartbeats 700000 in
lemma integral_schwartzAbelEnergyKernel_green (F G : SchwartzMap ℝ ℂ) (s t : ℝ) :
    (∫ q : ℝ in Ioi 1, schwartzAbelEnergyKernel F G (q, (s, t))) =
      (symmetricAbelGreen s t : ℂ) * (F s * conj (G t)) := by
  simp_rw [schwartzAbelEnergyKernel_indicator]
  rw [setIntegral_indicator measurableSet_Iio]
  have hs : Ioi (1 : ℝ) ∩ Iio (min s t) = Ioo 1 (min s t) := by ext x; simp [and_comm]
  rw [hs, ← integral_Ioc_eq_integral_Ioo, integral_mul_const, integral_complex_ofReal]
  rfl

set_option maxHeartbeats 700000 in
def schwartzAbelGreenEnergyKernel (F G : SchwartzMap ℝ ℂ) (p : ℝ × ℝ) : ℂ :=
  (symmetricAbelGreen p.1 p.2 : ℂ) * (F p.1 * conj (G p.2))

set_option maxHeartbeats 700000 in
lemma measurable_schwartzAbelGreenEnergyKernel (F G : SchwartzMap ℝ ℂ) :
    Measurable (schwartzAbelGreenEnergyKernel F G) := by
  have hm : StronglyMeasurable (fun p : ℝ × ℝ =>
      ∫ q : ℝ in Ioi 1, schwartzAbelEnergyKernel F G (q, p)) :=
    (schwartzAbelEnergyKernel_measurable F G).stronglyMeasurable.integral_prod_left'
  have he : (fun p : ℝ × ℝ => ∫ q : ℝ in Ioi 1, schwartzAbelEnergyKernel F G (q, p)) =
      schwartzAbelGreenEnergyKernel F G :=
    funext (fun p => integral_schwartzAbelEnergyKernel_green F G p.1 p.2)
  rw [← he]
  exact hm.measurable

set_option maxHeartbeats 700000 in
theorem integrable_schwartzAbelGreenEnergyKernel (F G : SchwartzMap ℝ ℂ) :
    Integrable (schwartzAbelGreenEnergyKernel F G) (volume.prod volume) := by
  have hi := (integrable_schwartzAbelEnergyKernel F G).integral_prod_right
  apply hi.congr
  exact Eventually.of_forall (fun p => integral_schwartzAbelEnergyKernel_green F G p.1 p.2)

set_option maxHeartbeats 700000 in
theorem schwartzAbelEnergy_eq_green (F G : SchwartzMap ℝ ℂ) :
    (∫ q : ℝ in Ioi 1, (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
      conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t))) =
      ∫ p : ℝ × ℝ, schwartzAbelGreenEnergyKernel F G p ∂volume.prod volume := by
  rw [← integral_schwartzAbelEnergyKernel F G,
    integral_prod_symm _ (integrable_schwartzAbelEnergyKernel F G)]
  exact integral_congr_ae (Eventually.of_forall (fun p => integral_schwartzAbelEnergyKernel_green F G p.1 p.2))

set_option maxHeartbeats 700000 in
theorem hankelSourceTransform_abelKernel {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 < q) :
    hankelSourceTransform g q = -(2 / Real.pi : ℂ) *
      ∫ s : ℝ in Ioi q, schwartzAbelKernel (physicalCosineDerivativeSchwartz g hY) q s := by
  rw [hankelSourceTransform_classical_abel_inverse g hY hq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [schwartzAbelKernel]
  rw [physicalCosineDerivativeSchwartz_apply]

set_option maxHeartbeats 700000 in
def highHankelEnergy {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) : ℂ :=
  ∫ q : ℝ in Ioi 1, (q : ℂ) * (hankelSourceTransform g q * conj (hankelSourceTransform h q))

set_option maxHeartbeats 700000 in
theorem highHankelEnergy_eq_green {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) :
    highHankelEnergy g h = (4 / Real.pi ^ 2 : ℂ) *
      ∫ p : ℝ × ℝ, schwartzAbelGreenEnergyKernel
        (physicalCosineDerivativeSchwartz g hY) (physicalCosineDerivativeSchwartz h hZ) p
        ∂volume.prod volume := by
  rw [← schwartzAbelEnergy_eq_green, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q hq
  dsimp only [highHankelEnergy]
  rw [hankelSourceTransform_abelKernel g hY hq, hankelSourceTransform_abelKernel h hZ hq,
    map_mul]
  have hc : conj (-(2 / Real.pi : ℂ)) = -(2 / Real.pi : ℂ) := by
    simp only [map_neg, map_div₀, map_ofNat, Complex.conj_ofReal]
  rw [hc]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignHyperbolicCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 700000 in
lemma cosh_image_positive : Real.cosh '' Ioi (0 : ℝ) = Ioi 1 := by
  ext s
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Real.one_lt_cosh.mpr hu.ne'
  · intro hs
    exact ⟨Real.arcosh s, Real.arcosh_pos hs, Real.cosh_arcosh hs.le⟩

set_option maxHeartbeats 700000 in
theorem integral_cosh_positive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ s : ℝ in Ioi 1, f s) = ∫ u : ℝ in Ioi 0, Real.sinh u • f (Real.cosh u) := by
  have hh := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_cosh u).hasDerivWithinAt)
    (Real.cosh_injOn.mono Ioi_subset_Ici_self) f
  rw [cosh_image_positive] at hh
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [abs_of_pos (Real.sinh_pos_iff.mpr hu)]

set_option maxHeartbeats 700000 in
lemma symmetricAbelGreen_eq_zero_of_left_le {s t : ℝ} (hs : s ≤ 1) : symmetricAbelGreen s t = 0 := by
  have hh : Ioc (1 : ℝ) (min s t) = ∅ := Ioc_eq_empty_of_le ((min_le_left s t).trans hs)
  simp only [symmetricAbelGreen, hh, setIntegral_empty]

set_option maxHeartbeats 700000 in
lemma symmetricAbelGreen_eq_zero_of_right_le {s t : ℝ} (ht : t ≤ 1) : symmetricAbelGreen s t = 0 := by
  rw [symmetricAbelGreen_comm]
  exact symmetricAbelGreen_eq_zero_of_left_le ht

set_option maxHeartbeats 700000 in
theorem integral_schwartzAbelGreenEnergyKernel_positive (F G : SchwartzMap ℝ ℂ) :
    (∫ p : ℝ × ℝ, schwartzAbelGreenEnergyKernel F G p ∂volume.prod volume) =
      ∫ s : ℝ in Ioi 1, ∫ t : ℝ in Ioi 1, (symmetricAbelGreen s t : ℂ) * (F s * conj (G t)) := by
  have he : schwartzAbelGreenEnergyKernel F G =
      (Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ)).indicator (schwartzAbelGreenEnergyKernel F G) := by
    funext p
    by_cases hs : 1 < p.1 <;> by_cases ht : 1 < p.2
    · simp [hs, ht]
    · simp [schwartzAbelGreenEnergyKernel, symmetricAbelGreen_eq_zero_of_right_le (le_of_not_gt ht), hs, ht]
    · simp [schwartzAbelGreenEnergyKernel, symmetricAbelGreen_eq_zero_of_left_le (le_of_not_gt hs), hs, ht]
    · simp [schwartzAbelGreenEnergyKernel, symmetricAbelGreen_eq_zero_of_left_le (le_of_not_gt hs), hs, ht]
  have hi := (integrable_schwartzAbelGreenEnergyKernel F G).restrict
    (s := Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ))
  rw [he, integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi), ← Measure.prod_restrict]
  exact integral_prod _ (by simpa only [Measure.prod_restrict] using hi)

set_option maxHeartbeats 700000 in
theorem integral_schwartzAbelGreenEnergyKernel_hyperbolic (F G : SchwartzMap ℝ ℂ) :
    (∫ p : ℝ × ℝ, schwartzAbelGreenEnergyKernel F G p ∂volume.prod volume) =
      ∫ u : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0,
        (symmetricAbelGreen (Real.cosh u) (Real.cosh v) : ℂ) *
          ((Real.sinh u • F (Real.cosh u)) * conj (Real.sinh v • G (Real.cosh v))) := by
  rw [integral_schwartzAbelGreenEnergyKernel_positive,
    integral_cosh_positive (fun s : ℝ => ∫ t : ℝ in Ioi 1, (symmetricAbelGreen s t : ℂ) * (F s * conj (G t)))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [integral_cosh_positive, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignCoshIntegrability.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal


set_option maxHeartbeats 700000 in
theorem lintegral_cosh_positive (f : ℝ → ℝ≥0∞) :
    (∫⁻ s : ℝ in Ioi 1, f s) =
      ∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (Real.sinh u) * f (Real.cosh u) := by
  have hh := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_cosh u).hasDerivWithinAt)
    (Real.cosh_injOn.mono Ioi_subset_Ici_self) f
  rw [cosh_image_positive] at hh
  rw [hh]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [abs_of_pos (Real.sinh_pos_iff.mpr hu)]

set_option maxHeartbeats 700000 in
def coshPairPullback (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (Real.sinh p.1 * Real.sinh p.2) • f (Real.cosh p.1, Real.cosh p.2)

set_option maxHeartbeats 700000 in
lemma measurable_coshPairPullback {f : ℝ × ℝ → ℂ} (hf : Measurable f) :
    Measurable (coshPairPullback f) :=
  ((Real.continuous_sinh.measurable.comp measurable_fst).mul
    (Real.continuous_sinh.measurable.comp measurable_snd)).smul
    (hf.comp ((Real.continuous_cosh.measurable.comp measurable_fst).prodMk
      (Real.continuous_cosh.measurable.comp measurable_snd)))

set_option maxHeartbeats 700000 in
theorem lintegral_enorm_coshPairPullback (f : ℝ × ℝ → ℂ) :
    (∫⁻ u : ℝ in Ioi 0, ∫⁻ v : ℝ in Ioi 0, ‖coshPairPullback f (u, v)‖ₑ) =
      ∫⁻ s : ℝ in Ioi 1, ∫⁻ t : ℝ in Ioi 1, ‖f (s, t)‖ₑ := by
  rw [lintegral_cosh_positive]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [lintegral_cosh_positive, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only [coshPairPullback]
  rw [← ofReal_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.sinh_pos_iff.mpr hu) (Real.sinh_pos_iff.mpr hv)),
    ENNReal.ofReal_mul (mul_nonneg (Real.sinh_pos_iff.mpr hu).le (Real.sinh_pos_iff.mpr hv).le),
    ENNReal.ofReal_mul (Real.sinh_pos_iff.mpr hu).le, ofReal_norm, mul_assoc]

set_option maxHeartbeats 700000 in
theorem integrable_coshPairPullback {f : ℝ × ℝ → ℂ} (hm : Measurable f)
    (hi : Integrable f ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ))))) :
    Integrable (coshPairPullback f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine ⟨(measurable_coshPairPullback hm).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_prod _ (measurable_coshPairPullback hm).enorm.aemeasurable,
    lintegral_enorm_coshPairPullback, ← lintegral_prod _ hm.enorm.aemeasurable]
  exact hi.2

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignHeatDerivative.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ContDiff


set_option maxHeartbeats 700000 in
def cosineHeatDerivative {Y : ℝ} (g : LogTest Y) (u : ℝ) : ℂ :=
  Real.sinh u • deriv (physicalCosineSource g) (Real.cosh u)

set_option maxHeartbeats 700000 in
lemma hasDerivAt_cosineHeatProfile {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (u : ℝ) :
    HasDerivAt (cosineHeatProfile g) (cosineHeatDerivative g u) u := by
  exact (((physicalCosineSource_contDiff g hY).differentiable (by simp) (Real.cosh u)).hasDerivAt).scomp u
    (Real.hasDerivAt_cosh u)

set_option maxHeartbeats 700000 in
lemma deriv_cosineHeatProfile {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    deriv (cosineHeatProfile g) = cosineHeatDerivative g :=
  funext (fun u => (hasDerivAt_cosineHeatProfile g hY u).deriv)

set_option maxHeartbeats 700000 in
lemma continuous_cosineHeatDerivative {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Continuous (cosineHeatDerivative g) := by
  have he : deriv (physicalCosineSource g) = (physicalCosineDerivativeSchwartz g hY : ℝ → ℂ) :=
    (funext (physicalCosineDerivativeSchwartz_apply g hY)).symm
  unfold cosineHeatDerivative
  rw [he]
  exact Real.continuous_sinh.smul ((physicalCosineDerivativeSchwartz g hY).continuous.comp Real.continuous_cosh)

set_option maxHeartbeats 700000 in
lemma cosineHeatDerivative_neg {Y : ℝ} (g : LogTest Y) (u : ℝ) :
    cosineHeatDerivative g (-u) = -cosineHeatDerivative g u := by
  simp only [cosineHeatDerivative, Real.sinh_neg, Real.cosh_neg, neg_smul]

set_option maxHeartbeats 700000 in
theorem norm_cosineHeatDerivative_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (u : ℝ) :
    ‖cosineHeatDerivative g u‖ ≤
      (2 * (SchwartzMap.seminorm ℂ 2 0) (physicalCosineDerivativeSchwartz g hY)) * Real.exp (-|u|) := by
  let F := physicalCosineDerivativeSchwartz g hY
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 2 (Real.cosh u)
  rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos u)] at hs
  have hsc : |Real.sinh u| ≤ Real.cosh u := by
    have hsq := Real.cosh_sq_sub_sinh_sq u
    nlinarith [Real.cosh_pos u, abs_nonneg (Real.sinh u), sq_abs (Real.sinh u)]
  have hn : ‖cosineHeatDerivative g u‖ = |Real.sinh u| * ‖F (Real.cosh u)‖ := by
    rw [cosineHeatDerivative, ← physicalCosineDerivativeSchwartz_apply g hY, norm_smul, Real.norm_eq_abs]
  have hm : ‖cosineHeatDerivative g u‖ * Real.cosh u ≤ (SchwartzMap.seminorm ℂ 2 0) F := by
    rw [hn]
    calc
      _ ≤ Real.cosh u * ‖F (Real.cosh u)‖ * Real.cosh u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc (norm_nonneg _)) (Real.cosh_pos u).le
      _ = (Real.cosh u) ^ 2 * ‖F (Real.cosh u)‖ := by ring
      _ ≤ _ := hs
  have he : Real.exp |u| ≤ 2 * Real.cosh u := by
    rw [← Real.cosh_abs u, Real.cosh_eq]
    linarith [Real.exp_pos (-|u|)]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ ‖cosineHeatDerivative g u‖ * (2 * Real.cosh u) :=
      mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ _ := by nlinarith

set_option maxHeartbeats 700000 in
theorem integrable_cosineHeatDerivative {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Integrable (cosineHeatDerivative g) := by
  let C := 2 * (SchwartzMap.seminorm ℂ 2 0) (physicalCosineDerivativeSchwartz g hY)
  have hm : IntegrableOn (cosineHeatDerivative g) (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).const_mul C).mono'
      (continuous_cosineHeatDerivative g hY).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    have hu' : u ≤ 0 := hu
    simpa only [one_mul, abs_of_nonpos hu', neg_neg] using norm_cosineHeatDerivative_le g hY u
  have hp : IntegrableOn (cosineHeatDerivative g) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul C).mono'
      (continuous_cosineHeatDerivative g hY).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    simpa only [neg_one_mul, abs_of_pos hu'] using norm_cosineHeatDerivative_le g hY u
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

set_option maxHeartbeats 700000 in
theorem cosineHeatDerivative_fourier {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (w : ℝ) :
    𝓕 (cosineHeatDerivative g) w =
      -(2 * Real.pi * Complex.I * (w : ℂ)) * sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) := by
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hh := Real.fourier_deriv (integrable_cosineHeatProfile g hYp)
    (fun u => (hasDerivAt_cosineHeatProfile g hYp u).differentiableAt)
    (by rw [deriv_cosineHeatProfile g hYp]; exact integrable_cosineHeatDerivative g hYp)
  rw [deriv_cosineHeatProfile g hYp] at hh
  rw [congrFun hh w, cosineHeatProfile_fourier g hY w]
  simp only [smul_eq_mul, mul_neg, neg_mul]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignHeatGreen.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 700000 in
def heatGreenEnergyKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (p : ℝ × ℝ) : ℂ :=
  (symmetricAbelGreen (Real.cosh p.1) (Real.cosh p.2) : ℂ) *
    (cosineHeatDerivative g p.1 * conj (cosineHeatDerivative h p.2))

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignFourierPairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform ComplexConjugate Convolution


set_option maxHeartbeats 700000 in
lemma fourier_conj_eq_conj_fourierInv (f : ℝ → ℂ) (w : ℝ) :
    𝓕 (fun x : ℝ => conj (f x)) w = conj (𝓕⁻ f w) := by
  rw [Real.fourier_eq', Real.fourierInv_eq', ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I, mul_neg]
    congr 2
    push_cast
    ring)

set_option maxHeartbeats 700000 in
theorem integral_mul_conj_eq_fourier {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfg : Integrable (𝓕 g)) (hcg : Continuous g) :
    (∫ x : ℝ, f x * conj (g x)) = ∫ w : ℝ, 𝓕 f w * conj (𝓕 g w) := by
  have hc : Integrable (fun w : ℝ => conj (𝓕 g w)) := by
    have hh := Complex.conjCLE.toContinuousLinearMap.integrable_comp hfg
    change Integrable (fun w : ℝ => Complex.conjCLE (𝓕 g w)) at hh
    simpa only [Complex.conjCLE_apply] using hh
  have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hc
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext
    rfl
  rw [hflip] at hh
  change (∫ w : ℝ, 𝓕 f w * conj (𝓕 g w)) =
    ∫ x : ℝ, f x * 𝓕 (fun w : ℝ => conj (𝓕 g w)) x at hh
  have hinv : 𝓕⁻ (𝓕 g) = g := funext (fun x => hg.fourierInv_fourier_eq hfg hcg.continuousAt)
  simp_rw [fourier_conj_eq_conj_fourierInv, hinv] at hh
  exact hh.symm

set_option maxHeartbeats 700000 in
def convolutionPairKernel (k f g : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (f p.2 * k (p.1 - p.2)) * conj (g p.1)

set_option maxHeartbeats 700000 in
theorem integrable_convolutionPairKernel {k f g : ℝ → ℂ} (hk : Integrable k) (hf : Integrable f)
    (hmg : AEStronglyMeasurable g) {B : ℝ} (hB : ∀ x : ℝ, ‖g x‖ ≤ B) :
    Integrable (convolutionPairKernel k f g) (volume.prod volume) := by
  have hi := hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hk
  have hb := hf.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk.norm
  have hm : AEStronglyMeasurable (convolutionPairKernel k f g) (volume.prod volume) := by
    exact hi.aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hmg.comp_fst)
  apply (hb.const_mul B).mono' hm
  exact Eventually.of_forall (fun p => by
    simp only [convolutionPairKernel, norm_mul, Complex.norm_conj, ContinuousLinearMap.mul_apply']
    calc
      _ ≤ (‖f p.2‖ * ‖k (p.1 - p.2)‖) * B :=
        mul_le_mul_of_nonneg_left (hB p.1) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring)

set_option maxHeartbeats 700000 in
theorem integral_convolutionPairKernel {k f g : ℝ → ℂ} (hk : Integrable k) (hf : Integrable f)
    (hmg : AEStronglyMeasurable g) {B : ℝ} (hB : ∀ x : ℝ, ‖g x‖ ≤ B) :
    (∫ p : ℝ × ℝ, convolutionPairKernel k f g p ∂volume.prod volume) =
      ∫ x : ℝ, (f ⋆[ContinuousLinearMap.mul ℂ ℂ] k) x * conj (g x) := by
  rw [integral_prod _ (integrable_convolutionPairKernel hk hf hmg hB)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    dsimp only [convolutionPairKernel]
    rw [integral_mul_const]
    rfl)

set_option maxHeartbeats 700000 in
theorem convolutionPairKernel_fourier {k f g : ℝ → ℂ} (hk : Integrable k) (hf : Integrable f)
    (hg : Integrable g) (hfg : Integrable (𝓕 g)) (hcg : Continuous g)
    {B : ℝ} (hB : ∀ x : ℝ, ‖g x‖ ≤ B) :
    (∫ p : ℝ × ℝ, convolutionPairKernel k f g p ∂volume.prod volume) =
      ∫ w : ℝ, (𝓕 f w * 𝓕 k w) * conj (𝓕 g w) := by
  rw [integral_convolutionPairKernel hk hf hg.aestronglyMeasurable hB,
    integral_mul_conj_eq_fourier (hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hk) hg hfg hcg]
  exact integral_congr_ae (Eventually.of_forall (fun w => by
    dsimp only
    rw [Real.fourier_mul_convolution_eq hf hk]))

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignQuadrants.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

theorem integral_eq_positive_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f) :
    (∫ x : ℝ, f x) = ∫ x : ℝ in Ioi 0, f x + f (-x) := by
  have hn : (∫ x : ℝ in Ioi 0, f (-x)) = ∫ x : ℝ in Iic 0, f x := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 f
  rw [integral_add hf.integrableOn hf.comp_neg.integrableOn, hn, add_comm]
  exact (intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn).symm

theorem integral_eq_positive_quadrants {f : ℝ × ℝ → ℂ}
    (hi : Integrable f (volume.prod volume)) (hf : ∀ u : ℝ, Integrable (fun v : ℝ => f (u, v))) :
    (∫ p : ℝ × ℝ, f p ∂volume.prod volume) =
      ∫ u : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0,
        (f (u, v) + f (u, -v)) + (f (-u, v) + f (-u, -v)) := by
  rw [integral_prod _ hi, integral_eq_positive_pair hi.integral_prod_left]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [integral_eq_positive_pair (hf u), integral_eq_positive_pair (hf (-u))]
  simpa only [Pi.add_apply] using
    (integral_add ((hf u).integrableOn.add (hf u).comp_neg.integrableOn)
      ((hf (-u)).integrableOn.add (hf (-u)).comp_neg.integrableOn)).symm

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/LogTanhFourier/Expansion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal


set_option maxHeartbeats 700000 in
def logTanhTerm (n : ℕ) (x : ℝ) : ℝ :=
  2 / (2 * (n : ℝ) + 1) * Real.exp (-(2 * (n : ℝ) + 1) * |x|)

set_option maxHeartbeats 700000 in
lemma logTanhTerm_nonneg (n : ℕ) (x : ℝ) : 0 ≤ logTanhTerm n x := by
  unfold logTanhTerm
  positivity

set_option maxHeartbeats 700000 in
lemma logTanhKernel_abs (x : ℝ) : logTanhKernel |x| = logTanhKernel x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, logTanhKernel_neg]

set_option maxHeartbeats 700000 in
lemma logTanhKernel_eq_logs {x : ℝ} (hx : x ≠ 0) :
    logTanhKernel x = Real.log (1 - Real.exp (-|x|)) -
      Real.log (1 + Real.exp (-|x|)) := by
  have hxp : 0 < |x| := abs_pos.mpr hx
  have ht : 0 < Real.tanh (|x| / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  rw [← logTanhKernel_abs, logTanhKernel, abs_of_pos ht]
  have he : Real.exp (-|x|) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hxp)
  rw [← Real.log_div (sub_pos.mpr he).ne' (by positivity : (1 + Real.exp (-|x|)) ≠ 0)]
  congr 1
  rw [Real.tanh_eq]
  have hmul : Real.exp (|x| / 2) * Real.exp (-|x|) = Real.exp (-(|x| / 2)) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  field_simp
  nlinarith

set_option maxHeartbeats 700000 in
lemma hasSum_logTanhTerm {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun n : ℕ => logTanhTerm n x) (-logTanhKernel x) := by
  have hxp : 0 < |x| := abs_pos.mpr hx
  have he : |Real.exp (-|x|)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hxp)
  convert Real.hasSum_log_sub_log_of_abs_lt_one he using 1
  · ext n
    rw [logTanhTerm, ← Real.exp_nat_mul]
    push_cast
    congr 1 <;> ring
  · rw [logTanhKernel_eq_logs hx]
    ring

set_option maxHeartbeats 700000 in
lemma ae_hasSum_logTanhTerm :
    ∀ᵐ x : ℝ, HasSum (fun n : ℕ => logTanhTerm n x) (-logTanhKernel x) := by
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 from ae_iff.mpr (by simp)] with x hx
  exact hasSum_logTanhTerm hx

set_option maxHeartbeats 700000 in
lemma integrable_exp_neg_abs_expansion {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos (show 0 < x from hx)]
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic ha 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    dsimp only
    rw [abs_of_nonpos (show x ≤ 0 from hx)]
    congr 1
    ring
  have := integrableOn_union.mpr ⟨hneg, hpos⟩
  simpa using this

set_option maxHeartbeats 700000 in
lemma integral_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, Real.exp (-a * |x|)) = 2 / a := by
  rw [integral_comp_abs (f := fun x => Real.exp (-a * x)),
    integral_exp_mul_Ioi (neg_neg_of_pos ha) 0]
  simp
  ring

set_option maxHeartbeats 700000 in
lemma integrable_logTanhTerm (n : ℕ) : Integrable (logTanhTerm n) := by
  exact (integrable_exp_neg_abs_expansion (by positivity : 0 < 2 * (n : ℝ) + 1)).const_mul _

set_option maxHeartbeats 700000 in
lemma integral_logTanhTerm (n : ℕ) :
    (∫ x : ℝ, logTanhTerm n x) = 4 / (2 * (n : ℝ) + 1) ^ 2 := by
  unfold logTanhTerm
  rw [integral_const_mul, integral_exp_neg_abs (by positivity)]
  field_simp
  <;> ring

set_option maxHeartbeats 700000 in
lemma summable_integral_logTanhTerm :
    Summable (fun n : ℕ => ∫ x : ℝ, logTanhTerm n x) := by
  simp_rw [integral_logTanhTerm]
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine (hs.mul_left 4).of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  rw [mul_one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

set_option maxHeartbeats 700000 in
lemma measurable_logTanhKernel : Measurable logTanhKernel := by
  unfold logTanhKernel
  simp only [Real.tanh_eq_sinh_div_cosh]
  fun_prop

set_option maxHeartbeats 700000 in
lemma integrable_logTanhKernel : Integrable logTanhKernel := by
  refine ⟨measurable_logTanhKernel.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hbound : (∫⁻ x : ℝ, ‖logTanhKernel x‖ₑ) ≤
      ∑' n : ℕ, ∫⁻ x : ℝ, ‖logTanhTerm n x‖ₑ := by
    rw [← lintegral_tsum (fun n => (integrable_logTanhTerm n).aestronglyMeasurable.enorm)]
    apply lintegral_mono_ae
    filter_upwards [ae_hasSum_logTanhTerm] with x hx
    rw [← enorm_neg, ← hx.tsum_eq]
    exact enorm_tsum_le_tsum_enorm
  refine hbound.trans_lt ?_
  have hnorm : Summable (fun n : ℕ => ∫ x : ℝ, ‖logTanhTerm n x‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (logTanhTerm_nonneg _ _)] using
      summable_integral_logTanhTerm
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (integrable_logTanhTerm _)]
  exact hnorm.tsum_ofReal_ne_top.lt_top

end
end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignConvolutionEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate


end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignHeatFourierIntegrable.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 600000 in
theorem integrable_mul_sameSignTransform_real {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Integrable (fun t : ℝ => (t : ℂ) * sameSignTransform g.physical (t : ℂ)) := by
  let C : ℝ := Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g
  have hC : 0 ≤ C := by
    have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have hD := derivativeBudget_nonneg g
    dsimp [C]
    positivity
  have hc : Continuous (fun t : ℝ => (t : ℂ) * sameSignTransform g.physical (t : ℂ)) :=
    Complex.continuous_ofReal.mul (continuous_sameSignTransform_real g hY)
  apply (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hr : 0 ≤ |t| := abs_nonneg t
    have hden : |t| * (1 + t ^ 2) ≤ (1 + |t|) ^ 4 := by
      calc
        _ ≤ (1 + |t|) * (1 + |t|) ^ 2 :=
          mul_le_mul (by linarith) (by nlinarith [sq_abs t]) (by positivity) (by positivity)
        _ = (1 + |t|) ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + |t|) (by norm_num : 3 ≤ 4)
    apply (mul_le_mul_of_nonneg_left (sameSignTransform_real_upper g hY) hr).trans
    change |t| * (C / (1 + |t|) ^ 4) ≤ C * (1 + t ^ 2)⁻¹
    rw [← div_eq_mul_inv]
    calc
      _ = (|t| * C) / (1 + |t|) ^ 4 := by ring
      _ ≤ _ := (div_le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 4) (by positivity)).mpr
        (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hden)]))

set_option maxHeartbeats 600000 in
theorem integrable_cosineHeatDerivative_fourier {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Integrable (𝓕 (cosineHeatDerivative g)) := by
  have hi := ((integrable_mul_sameSignTransform_real g hY).comp_mul_left' Real.pi_ne_zero).const_mul
    (-2 * Complex.I)
  apply hi.congr
  exact Eventually.of_forall (fun w => by
    dsimp only
    rw [cosineHeatDerivative_fourier g hY]
    push_cast
    ring)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignFourierEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate


end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/LogTanhFourier/Exponential.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform Real
open scoped Topology ENNReal FourierTransform


set_option maxHeartbeats 700000 in
lemma fourier_exp_neg_abs {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (fun x : ℝ => (Real.exp (-a * |x|) : ℂ)) w =
      ((2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) := by
  let z : ℂ := ((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I
  have hz : z.re = 0 := by simp [z]
  have hp : (-(a : ℂ) + z).re < 0 := by simp [hz]; linarith
  have hm : 0 < ((a : ℂ) + z).re := by simpa [hz] using ha
  let F : ℝ → ℂ := fun x => Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) *
    (Real.exp (-a * |x|) : ℂ)
  have heq {x : ℝ} : F x = Complex.exp (z * x + ↑(-a * |x|)) := by
    dsimp [F, z]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hpos : ∀ x ∈ Ioi (0 : ℝ), F x = Complex.exp ((-(a : ℂ) + z) * x) := by
    intro x hx
    rw [heq, abs_of_pos (show 0 < x from hx)]
    congr 1
    push_cast
    ring
  have hneg : ∀ x ∈ Iic (0 : ℝ), F x = Complex.exp (((a : ℂ) + z) * x) := by
    intro x hx
    rw [heq, abs_of_nonpos (show x ≤ 0 from hx)]
    congr 1
    push_cast
    ring
  have hip : IntegrableOn F (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hp 0).congr_fun (fun x hx => (hpos x hx).symm) measurableSet_Ioi
  have him : IntegrableOn F (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hm 0).congr_fun (fun x hx => (hneg x hx).symm) measurableSet_Iic
  rw [fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, F x) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi him hip]
  rw [setIntegral_congr_fun measurableSet_Iic hneg,
    setIntegral_congr_fun measurableSet_Ioi hpos,
    integral_exp_mul_complex_Iic hm, integral_exp_mul_complex_Ioi hp]
  have hmz : (a : ℂ) + z ≠ 0 := by
    intro h
    have hr : a = 0 := by simpa [hz] using congrArg Complex.re h
    exact ha.ne' hr
  have hpz : -(a : ℂ) + z ≠ 0 := by
    intro h
    have hr : a = 0 := by simpa [hz] using congrArg Complex.re h
    exact ha.ne' hr
  have hprod : ((a : ℂ) + z) * (-(a : ℂ) + z) =
      -((a ^ 2 + (2 * Real.pi * w) ^ 2 : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div, ← sub_eq_add_neg]
  change 1 / ((a : ℂ) + z) - 1 / (-(a : ℂ) + z) = _
  rw [div_sub_div _ _ hmz hpz, one_mul, mul_one, hprod]
  rw [show -(a : ℂ) + z - ((a : ℂ) + z) = -(2 * (a : ℂ)) by ring,
    neg_div_neg_eq]
  push_cast
  ring

end
end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/LogTanhFourier/MittagLeffler.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


set_option maxHeartbeats 700000 in
def oddResolvent (a : ℝ) (n : ℕ) : ℝ := 1 / ((2 * (n : ℝ) + 1) ^ 2 + a ^ 2)

set_option maxHeartbeats 700000 in
lemma summable_oddResolvent (a : ℝ) : Summable (oddResolvent a) := by
  have hs : Summable (fun n : ℕ => 1 / (2 * (n : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      (show Function.Injective (fun n : ℕ => 2 * n + 1) by intro n m h; dsimp only at h; omega)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using this
  refine hs.of_nonneg_of_le (fun n => by unfold oddResolvent; positivity) ?_
  intro n
  unfold oddResolvent
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  nlinarith [sq_nonneg a]

set_option maxHeartbeats 700000 in
lemma cot_half_add_imag (a : ℝ) :
    Complex.cot ((Real.pi : ℂ) * ((1 + (a : ℂ) * Complex.I) / 2)) =
      -(Real.tanh (Real.pi * a / 2) : ℂ) * Complex.I := by
  rw [show (Real.pi : ℂ) * ((1 + (a : ℂ) * Complex.I) / 2) =
      ((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 by push_cast; ring,
    Complex.cot, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two,
    Complex.sin_mul_I, Complex.cos_mul_I, Complex.ofReal_tanh,
    Complex.tanh_eq_sinh_div_cosh]
  ring

set_option maxHeartbeats 700000 in
lemma inv_half_add_imag_im (b a : ℝ) (hb : b ≠ 0) :
    (1 / (((b : ℂ) + (a : ℂ) * Complex.I) / 2)).im = -2 * a / (b ^ 2 + a ^ 2) := by
  have hd : b ^ 2 + a ^ 2 ≠ 0 := ne_of_gt (by positivity)
  simp [Complex.div_im, Complex.div_re, Complex.normSq_apply]
  field_simp [hd]
  <;> ring

set_option maxHeartbeats 700000 in
lemma oddResolvent_cot_term_im (a : ℝ) (n : ℕ) :
    (cotTerm ((1 + (a : ℂ) * Complex.I) / 2) n).im =
      -2 * a * (oddResolvent a n + oddResolvent a (n + 1)) := by
  have hminus : (1 + (a : ℂ) * Complex.I) / 2 - (n + 1) =
      (((-(2 * (n : ℝ) + 1) : ℝ) : ℂ) + (a : ℂ) * Complex.I) / 2 := by
    push_cast
    ring
  have hplus : (1 + (a : ℂ) * Complex.I) / 2 + (n + 1) =
      (((2 * ((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) + (a : ℂ) * Complex.I) / 2 := by
    push_cast
    ring
  rw [cotTerm, Complex.add_im, hminus, hplus,
    inv_half_add_imag_im _ _ (neg_ne_zero.mpr (by positivity)),
    inv_half_add_imag_im _ _ (by positivity)]
  unfold oddResolvent
  rw [neg_sq]
  ring

set_option maxHeartbeats 700000 in
lemma oddResolvent_inv_im (a : ℝ) :
    (1 / ((1 + (a : ℂ) * Complex.I) / 2)).im = -2 * a * oddResolvent a 0 := by
  simpa [oddResolvent, div_eq_mul_inv] using inv_half_add_imag_im 1 a one_ne_zero

set_option maxHeartbeats 700000 in
lemma tsum_oddResolvent {a : ℝ} (ha : a ≠ 0) :
    (∑' n : ℕ, oddResolvent a n) = Real.pi * Real.tanh (Real.pi * a / 2) / (4 * a) := by
  let z : ℂ := (1 + (a : ℂ) * Complex.I) / 2
  have hz : z ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have hi := congrArg Complex.im hn
    simp [z] at hi
    exact ha (by linarith)
  have hc := congrArg Complex.im (cot_series_rep' hz)
  rw [Complex.sub_im, Complex.im_tsum (summable_cotTerm hz)] at hc
  have hcval : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)).im =
      -Real.pi * Real.tanh (Real.pi * a / 2) := by
    rw [show z = (1 + (a : ℂ) * Complex.I) / 2 from rfl, cot_half_add_imag]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      mul_one, add_zero, zero_add, sub_zero]
    ring
  rw [hcval] at hc
  have hs := summable_oddResolvent a
  have hsucc : Summable (fun n : ℕ => oddResolvent a (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  change -Real.pi * Real.tanh (Real.pi * a / 2) -
    (1 / ((1 + (a : ℂ) * Complex.I) / 2)).im =
    ∑' n : ℕ, (cotTerm ((1 + (a : ℂ) * Complex.I) / 2) n).im at hc
  simp_rw [oddResolvent_cot_term_im, oddResolvent_inv_im] at hc
  rw [tsum_mul_left, hs.tsum_add hsucc] at hc
  have hsplit := hs.tsum_eq_zero_add
  apply (eq_div_iff (mul_ne_zero (by norm_num) ha)).mpr
  linear_combination hc + 2 * a * hsplit

end
end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/DoubleHeight/SourceHalfPlanePolar.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial
open scoped Topology ComplexConjugate


set_option maxHeartbeats 1000000 in
lemma integral_even_cosine_angle (F : ℝ → ℂ) (hF : Continuous F) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, F (r * Real.cos θ)) =
      (2 : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, F (r * Real.cos θ) := by
  have hc : Continuous (fun θ : ℝ => F (r * Real.cos θ)) := by fun_prop
  have hn : (∫ θ in -Real.pi..(0 : ℝ), F (r * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, F (r * Real.cos θ) := by
    have hh := intervalIntegral.integral_comp_neg
      (fun θ : ℝ => F (r * Real.cos θ)) (a := -Real.pi) (b := 0)
    simpa only [Real.cos_neg, neg_zero, neg_neg] using hh
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi),
    hn]
  ring

set_option maxHeartbeats 1000000 in
lemma integrable_radialWeightedPlane (R : SchwartzMap ℂ ℂ) (F : ℝ → ℂ)
    (hF : Continuous F) {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    Integrable (fun z : ℂ => R z * F z.re) := by
  have hc : Continuous (fun z : ℂ => R z * F z.re) := by fun_prop
  apply (R.integrable.norm.mul_const C).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound z.re) (norm_nonneg _))

set_option maxHeartbeats 1000000 in
lemma radialWeightedPlane_cartesian (R : SchwartzMap ℂ ℂ)
    (hR : ∀ z : ℂ, R z = R (‖z‖ : ℝ)) (F : ℝ → ℂ) (hF : Continuous F)
    {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    (∫ z : ℂ, R z * F z.re) = (2 : ℂ) *
      ∫ x : ℝ, ∫ y in Ioi (0 : ℝ), R ((x : ℂ) + (y : ℂ) * Complex.I) * F x := by
  let K : ℝ × ℝ → ℂ := fun p => R ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * F p.1
  have hi : Integrable K (volume.prod volume) := by
    have hh := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable
      (integrable_radialWeightedPlane R F hF hbound)
    change Integrable (fun p : ℝ × ℝ =>
      R (Complex.measurableEquivRealProd.symm p) * F (Complex.measurableEquivRealProd.symm p).re)
      volume at hh
    simpa only [Function.comp_apply, K, Measure.volume_eq_prod,
      Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using hh
  have he (x y : ℝ) : K (x, -y) = K (x, y) := by
    dsimp only [K]
    rw [hR ((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I),
      hR ((x : ℂ) + (y : ℂ) * Complex.I)]
    have hh : (x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
        conj ((x : ℂ) + (y : ℂ) * Complex.I) := by simp
    rw [hh, Complex.norm_conj]
  have hc : (∫ z : ℂ, R z * F z.re) = ∫ p : ℝ × ℝ, K p ∂volume.prod volume := by
    have hh := Complex.volume_preserving_equiv_real_prod.symm.integral_comp'
      (fun z : ℂ => R z * F z.re)
    simpa only [Function.comp_apply, K, Measure.volume_eq_prod,
      Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using hh.symm
  rw [hc, integral_prod _ hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  rw [integral_eq_positive_pair hx]
  simp only [he]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only [K]
  ring

set_option maxHeartbeats 1000000 in
lemma integrable_radialWeightedPolar (R : SchwartzMap ℂ ℂ) (F : ℝ → ℂ)
    (hF : Continuous F) {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    IntegrableOn (fun p : ℝ × ℝ => ((p.1 : ℂ) * R p.1) * F (p.1 * Real.cos p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
  have hr := (integrable_realAxisSchwartz_mul R).integrableOn (s := Ioi (0 : ℝ))
  have ha : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
    integrableOn_const (by simp)
  have hc : Continuous (fun p : ℝ × ℝ =>
      ((p.1 : ℂ) * R p.1) * F (p.1 * Real.cos p.2)) := by fun_prop
  rw [IntegrableOn, ← Measure.prod_restrict]
  apply ((hr.norm.mul_const C).mul_prod ha).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  simp only [norm_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (hbound _) (by positivity)

set_option maxHeartbeats 1000000 in
lemma radialWeightedPlane_polar (R : SchwartzMap ℂ ℂ)
    (hR : ∀ z : ℂ, R z = R (‖z‖ : ℝ)) (F : ℝ → ℂ) (hF : Continuous F)
    {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    (∫ z : ℂ, R z * F z.re) = (2 : ℂ) *
      ∫ r in Ioi (0 : ℝ), ((r : ℂ) * R r) *
        ∫ θ in (0 : ℝ)..Real.pi, F (r * Real.cos θ) := by
  rw [← Complex.integral_comp_polarCoord_symm]
  trans ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ((p.1 : ℂ) * R p.1) * F (p.1 * Real.cos p.2) ∂volume.prod volume
  · rw [Measure.volume_eq_prod]
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    dsimp only
    rw [hR (Complex.polarCoord.symm p), Complex.norm_polarCoord_symm,
      abs_of_pos (show 0 < p.1 from hp.1)]
    have hre : (Complex.polarCoord.symm p).re = p.1 * Real.cos p.2 := by
      simp only [Complex.polarCoord_symm_apply, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero]
    rw [hre, Complex.real_smul]
    ring
  · rw [setIntegral_prod _ (integrable_radialWeightedPolar R F hF hbound)]
    simp only [Prod.fst, Prod.snd, integral_const_mul]
    simp_rw [integral_even_cosine_angle F hF]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    ring

set_option maxHeartbeats 1000000 in
theorem radialSchwartz_halfPlanePolar (R : SchwartzMap ℂ ℂ)
    (hR : ∀ z : ℂ, R z = R (‖z‖ : ℝ)) (F : ℝ → ℂ) (hF : Continuous F)
    {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    (∫ r in Ioi (0 : ℝ), ((r : ℂ) * R r) *
      ∫ θ in (0 : ℝ)..Real.pi, F (r * Real.cos θ)) =
      ∫ x : ℝ, ∫ y in Ioi (0 : ℝ), R ((x : ℂ) + (y : ℂ) * Complex.I) * F x := by
  have hc := radialWeightedPlane_cartesian R hR F hF hbound
  have hp := radialWeightedPlane_polar R hR F hF hbound
  linear_combination (hc - hp) / 2

end
end Erdos287.DoubleHeight
end

