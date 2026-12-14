import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack42
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack45
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack47
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack48
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack52
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack53
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack57
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack58
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack59

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 60 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceHolomorphy.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (nAtiveSourceOrderStrip isOpen_nAtiveSourceOrderStrip schwartzCoshVector
  norm_exp_mul_schwartzCoshVector_le integrable_exp_neg_abs_expansion)


set_option maxHeartbeats 800000 in
theorem differentiableAt_complexOrderSource {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {ν : ℂ} (hν : ν ∈ nAtiveSourceOrderStrip) :
    DifferentiableAt ℂ (complexOrderSource g) ν := by
  let F := physicalCosineSchwartz g ha
  let bound : ℝ → ℝ := fun u => (4 * SchwartzMap.seminorm ℂ 2 0 F) * Real.exp (-|u|)
  have hb : Integrable bound := by
    simpa only [bound, neg_one_mul] using
      (integrable_exp_neg_abs_expansion (a := 1) (by norm_num)).const_mul
        (4 * SchwartzMap.seminorm ℂ 2 0 F)
  change DifferentiableAt ℂ (fun w => ∫ u : ℝ,
    Complex.exp (w * (u : ℂ)) * physicalCosineSource g (Real.cosh u)) ν
  apply (Erdos287.TauCetiPort.ComplexIntegral.hasDerivAt_integral_of_dominated_of_differentiableOn
    (U := nAtiveSourceOrderStrip) (bound := bound) isOpen_nAtiveSourceOrderStrip hν
    (fun w hw => (integrable_complexOrderSource g ha (le_of_lt hw)).aestronglyMeasurable)
    (Eventually.of_forall fun u w hw => ?_) hb
    (Eventually.of_forall fun u => ?_)).differentiableAt
  · simpa only [bound, F, schwartzCoshVector, physicalCosineSchwartz_apply] using
      norm_exp_mul_schwartzCoshVector_le F (le_of_lt hw) u
  · exact (show Differentiable ℂ (fun w : ℂ =>
      Complex.exp (w * (u : ℂ)) * physicalCosineSource g (Real.cosh u)) by
        fun_prop).differentiableOn

set_option maxHeartbeats 800000 in
theorem analyticOnNhd_complexOrderSource {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    AnalyticOnNhd ℂ (complexOrderSource g) nAtiveSourceOrderStrip := by
  apply (Complex.analyticOnNhd_iff_differentiableOn isOpen_nAtiveSourceOrderStrip).2
  intro ν hν
  exact (differentiableAt_complexOrderSource g ha hν).differentiableWithinAt

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignOrderContinuation.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.BesselTransform (sameSignTransform)
open Erdos287.KuznetsovRadial (nAtiveSourceOrderStrip isPreconnected_nAtiveSourceOrderStrip
  sin_orderHalf_ne_zero)
open BlueMod.SearsW.BesselTransform (besselIntegral)


set_option maxHeartbeats 800000 in
theorem complexOrderSource_cross_identity {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {ν : ℂ} (hν : ν ∈ nAtiveSourceOrderStrip) :
    (Real.pi : ℂ) * (besselIntegral g ν - besselIntegral g (-ν)) =
      -2 * Complex.sin ((Real.pi : ℂ) * ν / 2) * complexOrderSource g ν := by
  let F : ℂ → ℂ := fun w =>
    (Real.pi : ℂ) * (besselIntegral g w - besselIntegral g (-w))
  let G : ℂ → ℂ := fun w =>
    -2 * Complex.sin ((Real.pi : ℂ) * w / 2) * complexOrderSource g w
  have hF : AnalyticOnNhd ℂ F nAtiveSourceOrderStrip := by
    intro w hw
    exact analyticAt_const.mul ((analyticAt_besselIntegral_order g w).sub
      ((analyticAt_besselIntegral_order g (-w)).comp analyticAt_id.neg))
  have hG : AnalyticOnNhd ℂ G nAtiveSourceOrderStrip := by
    intro w hw
    exact (show AnalyticAt ℂ (fun z : ℂ =>
      -2 * Complex.sin ((Real.pi : ℂ) * z / 2)) w by fun_prop).mul
        (analyticOnNhd_complexOrderSource g ha w hw)
  have hI : Complex.I ∈ nAtiveSourceOrderStrip := by
    change |Complex.I.re| < 1
    norm_num
  have hIold : Complex.I ∈ Erdos287.BesselConnection.orderStrip := by
    change -(1 / 2 : ℝ) < Complex.I.re ∧ Complex.I.re < 1 / 2
    norm_num
  have hIsin : Complex.sin ((Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simpa only [Complex.ofReal_one, one_mul] using
      Erdos287.BesselConnection.sin_pi_imag_ne_zero (t := 1) (by norm_num)
  have hsincont : Continuous (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w)) := by
    fun_prop
  have hFG : F =ᶠ[𝓝 Complex.I] G := by
    filter_upwards [Erdos287.BesselConnection.isOpen_orderStrip.mem_nhds hIold,
      eventually_ne_nhds Complex.I_ne_zero,
      hsincont.continuousAt.eventually_ne hIsin] with w hw hw0 hwsin
    have hwstrip : w ∈ nAtiveSourceOrderStrip := by
      change |w.re| < 1
      apply abs_lt.mpr
      change -(1 / 2 : ℝ) < w.re ∧ w.re < 1 / 2 at hw
      constructor <;> linarith [hw.1, hw.2]
    have hhalf := sin_orderHalf_ne_zero hwstrip hw0
    have htwo : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have ht : w / (2 * Complex.I) ≠ 0 := div_ne_zero hw0 htwo
    have hp : 2 * Complex.I * (w / (2 * Complex.I)) = w := by field_simp
    have hsource := sameSignTransform_eq_neg_complexOrderSource g ha ht
      (by rw [hp]; exact hw) (by rw [hp]; exact hwsin)
    rw [hp, sameSignTransform_eq_orderQuotient g hw0] at hsource
    change (Real.pi : ℂ) * (besselIntegral g w - besselIntegral g (-w)) =
      -2 * Complex.sin ((Real.pi : ℂ) * w / 2) * complexOrderSource g w
    field_simp [hhalf] at hsource
    linear_combination hsource
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG
    isPreconnected_nAtiveSourceOrderStrip hI hFG hν

set_option maxHeartbeats 800000 in
theorem sameSignTransform_eq_neg_complexOrderSource_fullStrip {a b : ℝ}
    (g : WinTest a b) (ha : 0 < a) {t : ℂ} (ht : t ≠ 0)
    (hν : 2 * Complex.I * t ∈ nAtiveSourceOrderStrip) :
    sameSignTransform g.physical t = -complexOrderSource g (2 * Complex.I * t) := by
  have htwo : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hn : 2 * Complex.I * t ≠ 0 := mul_ne_zero htwo ht
  have hs := sin_orderHalf_ne_zero hν hn
  have hc := complexOrderSource_cross_identity g ha hν
  have hq := sameSignTransform_eq_orderQuotient g hn
  have hp : (2 * Complex.I * t) / (2 * Complex.I) = t := by field_simp
  rw [hp] at hq
  rw [hq]
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hs)).2
  linear_combination hc

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignVolterraKSource.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (integrable_cosh_order_div_cosh)


set_option maxHeartbeats 800000 in
def volterraKSourceJoint {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (ν : ℂ) (pv : ℝ × ℝ) : ℂ :=
  (Real.exp (-pv.1 * Real.cosh pv.2) : ℂ) * sameSignVolterraQuotientSchwartz g ha pv.1 *
    Complex.cosh (ν * (pv.2 : ℂ))

set_option maxHeartbeats 800000 in
lemma continuous_volterraKSourceJoint {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (ν : ℂ) :
    Continuous (volterraKSourceJoint g ha ν) := by
  unfold volterraKSourceJoint
  fun_prop

set_option maxHeartbeats 800000 in
lemma integrable_volterraKSourceJoint_fiber {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (ν : ℂ) (v : ℝ) :
    IntegrableOn (fun p : ℝ => volterraKSourceJoint g ha ν (p, v)) (Ioi 0) := by
  have hQ : IntegrableOn (sameSignVolterraQuotientSchwartz g ha) (Ioi (0 : ℝ)) :=
    (sameSignVolterraQuotientSchwartz g ha).integrable.integrableOn
  have he : Continuous (fun p : ℝ => (Real.exp (-p * Real.cosh v) : ℂ)) := by fun_prop
  have hh := hQ.bdd_mul he.aestronglyMeasurable
    (show ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ)), ‖(Real.exp (-p * Real.cosh v) : ℂ)‖ ≤ 1 by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      change 0 < p at hp
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos v]))
  change Integrable (fun p : ℝ => (Real.exp (-p * Real.cosh v) : ℂ) *
    sameSignVolterraQuotientSchwartz g ha p * Complex.cosh (ν * (v : ℂ)))
      (volume.restrict (Ioi (0 : ℝ)))
  exact hh.mul_const _

set_option maxHeartbeats 800000 in
lemma integral_norm_volterraKSourceJoint_fiber_le {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    (ν : ℂ) (v : ℝ) :
    (∫ p : ℝ in Ioi 0, ‖volterraKSourceJoint g ha ν (p, v)‖) ≤
      SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g ha) *
        (‖Complex.cosh (ν * (v : ℂ))‖ / Real.cosh v) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g ha)
  have he := integrableOn_exp_mul_Ioi (neg_neg_of_pos (Real.cosh_pos v)) 0
  have hInt : (∫ p : ℝ in Ioi 0, Real.exp (-Real.cosh v * p)) = 1 / Real.cosh v := by
    rw [integral_exp_mul_Ioi (neg_neg_of_pos (Real.cosh_pos v))]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  calc
    _ ≤ ∫ p : ℝ in Ioi 0, (C * ‖Complex.cosh (ν * (v : ℂ))‖) * Real.exp (-Real.cosh v * p) := by
      apply integral_mono_ae (integrable_volterraKSourceJoint_fiber g ha ν v).norm (he.const_mul _)
      apply Eventually.of_forall
      intro p
      dsimp only
      rw [volterraKSourceJoint, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hQ : ‖sameSignVolterraQuotientSchwartz g ha p‖ ≤ C :=
        SchwartzMap.norm_le_seminorm ℂ _ p
      have hp : -p * Real.cosh v = -Real.cosh v * p := by ring
      rw [hp]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQ (Real.exp_pos _).le) (norm_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul, hInt]; dsimp only [C]; ring

set_option maxHeartbeats 800000 in
lemma integrable_volterraKSourceJoint {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {ν : ℂ} (hν : |ν.re| < 1) :
    Integrable (volterraKSourceJoint g ha ν)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm := (continuous_volterraKSourceJoint g ha ν).aestronglyMeasurable
    (μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))
  apply (integrable_prod_iff' hm).mpr
  constructor
  · exact Eventually.of_forall (integrable_volterraKSourceJoint_fiber g ha ν)
  · have hinner : AEStronglyMeasurable (fun v : ℝ =>
        ∫ p : ℝ in Ioi 0, ‖volterraKSourceJoint g ha ν (p, v)‖) (volume.restrict (Ioi (0 : ℝ))) :=
      ((continuous_volterraKSourceJoint g ha ν).norm.stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Ioi (0 : ℝ)))).aestronglyMeasurable
    apply ((integrable_cosh_order_div_cosh hν).const_mul
      (SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g ha))).mono'
      hinner
    exact Eventually.of_forall (fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun p => norm_nonneg _))]
      exact integral_norm_volterraKSourceJoint_fiber_le g ha ν v)

set_option maxHeartbeats 800000 in
def sameSignVolterraKTransform {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (ν : ℂ) : ℂ :=
  ∫ p : ℝ in Ioi 0, (sameSignVolterraSource g ha p / (p : ℂ)) * Erdos287.BesselTransform.K ν p

set_option maxHeartbeats 800000 in
theorem sameSignVolterraKTransform_eq_laplace {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {ν : ℂ} (hν : |ν.re| < 1) :
    sameSignVolterraKTransform g ha ν =
      ∫ v : ℝ in Ioi 0, Complex.cosh (ν * (v : ℂ)) * sameSignVolterraLaplace g ha (Real.cosh v) := by
  have hj := integrable_volterraKSourceJoint g ha hν
  calc
    _ = ∫ p : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, volterraKSourceJoint g ha ν (p, v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro p hp
      dsimp only [sameSignVolterraKTransform]
      rw [sameSignVolterraSource_eq_mul_quotient, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),
        Erdos287.BesselTransform.K, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      unfold volterraKSourceJoint Erdos287.BesselTransform.kIntegrand
      ring
    _ = ∫ v : ℝ in Ioi 0, ∫ p : ℝ in Ioi 0, volterraKSourceJoint g ha ν (p, v) :=
      integral_integral_swap (f := fun p v : ℝ => volterraKSourceJoint g ha ν (p, v)) hj
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      dsimp only [sameSignVolterraLaplace]
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro p hp
      dsimp only
      rw [sameSignVolterraSource_eq_mul_quotient, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
      unfold volterraKSourceJoint
      rw [show -Real.cosh v * p = -p * Real.cosh v by ring]
      ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignVolterraKMehler.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (mehlerRow mehlerRow_eq_laplace_denominator norm_mehlerRow_le_cosh_inv
  integrable_cosh_order_div_cosh mehlerCoshRow mehlerCoshRow_eq_angular mehlerComplexAngle)


set_option maxHeartbeats 800000 in
def volterraMehlerJoint {a b : ℝ} (g : WinTest a b) (ν : ℂ) (qv : ℝ × ℝ) : ℂ :=
  (Complex.cosh (ν * (qv.2 : ℂ)) * mehlerRow qv.1 qv.2) * ((qv.1 : ℂ) * shiftedHankelSource g qv.1)

set_option maxHeartbeats 800000 in
lemma integrable_volterraMehlerJoint {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {ν : ℂ} (hν : |ν.re| < 1) :
    Integrable (volterraMehlerJoint g ν)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hH := continuous_shiftedHankelSource g ha
  have hrow : Continuous (fun qv : ℝ × ℝ => mehlerRow qv.1 qv.2) := by
    apply Complex.continuous_ofReal.comp
    apply continuous_const.div (by fun_prop)
    intro qv
    exact (Real.sqrt_pos.mpr (by positivity : 0 < 1 + qv.1 ^ 2 + (Real.sinh qv.2) ^ 2)).ne'
  have hc : Continuous (volterraMehlerJoint g ν) := by
    unfold volterraMehlerJoint
    fun_prop
  apply ((integrable_shiftedHankelSource_weight g ha).norm.mul_prod
    (integrable_cosh_order_div_cosh hν)).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun qv => by
    change ‖volterraMehlerJoint g ν qv‖ ≤ ‖(qv.1 : ℂ) * shiftedHankelSource g qv.1‖ *
      (‖Complex.cosh (ν * (qv.2 : ℂ))‖ / Real.cosh qv.2)
    rw [volterraMehlerJoint, norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_mehlerRow_le_cosh_inv _ _) (norm_nonneg _)) (norm_nonneg _)).trans_eq
      (by ring))

set_option maxHeartbeats 800000 in
theorem sameSignVolterraKTransform_eq_mehler {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {ν : ℂ} (hν : |ν.re| < 1) :
    sameSignVolterraKTransform g ha ν =
      ∫ q : ℝ in Ioi 0, mehlerCoshRow ν q * ((q : ℂ) * shiftedHankelSource g q) := by
  have hj := integrable_volterraMehlerJoint g ha hν
  rw [sameSignVolterraKTransform_eq_laplace g ha hν]
  simp_rw [sameSignVolterraLaplace_eq_hankelKernel g ha (Real.cosh_pos _)]
  calc
    _ = ∫ v : ℝ in Ioi 0, ∫ q : ℝ in Ioi 0, volterraMehlerJoint g ν (q, v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      dsimp only
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q _
      dsimp only
      rw [volterraMehlerJoint, mehlerRow_eq_laplace_denominator]
      ring
    _ = ∫ q : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, volterraMehlerJoint g ν (q, v) :=
      integral_integral_swap (f := fun v q : ℝ => volterraMehlerJoint g ν (q, v)) hj.swap
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q _
      dsimp only [volterraMehlerJoint, mehlerCoshRow]
      rw [integral_mul_const]

set_option maxHeartbeats 800000 in
theorem sameSignVolterraKTransform_eq_angular {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {ν : ℂ} (hν : |ν.re| < 1) :
    sameSignVolterraKTransform g ha ν =
      ((1 / 2 : ℂ) * (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹) *
        ∫ q : ℝ in Ioi 0, ((q : ℂ) * shiftedHankelSource g q) *
          (∫ θ : ℝ in 0..Real.pi, mehlerComplexAngle ν q θ) := by
  rw [sameSignVolterraKTransform_eq_mehler g ha hν]
  simp_rw [mehlerCoshRow_eq_angular hν]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q _
  dsimp only
  ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignVolterraAngular.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
def volterraAngularJoint {Y Y' : ℝ} (g : WinTest Y Y') (ν : ℂ) (qθ : ℝ × ℝ) : ℂ :=
  ((qθ.1 : ℂ) * shiftedHankelSource g qθ.1) * mehlerComplexAngle ν qθ.1 qθ.2

set_option maxHeartbeats 800000 in
lemma continuous_volterraAngularJoint {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (ν : ℂ) :
    Continuous (volterraAngularJoint g ν) := by
  have hH := continuous_shiftedHankelSource g hY
  have hU : Continuous (fun qθ : ℝ × ℝ => qθ.1 * Real.cos qθ.2) := by fun_prop
  have hA : Continuous (fun qθ : ℝ × ℝ => mehlerComplexAngle ν qθ.1 qθ.2) := by
    simpa only [mehlerComplexAngle_eq_sourceWeight, Function.comp_def] using
      (continuous_mehlerSourceWeight ν).comp hU
  exact ((Complex.continuous_ofReal.comp continuous_fst).mul (hH.comp continuous_fst)).mul hA

set_option maxHeartbeats 800000 in
theorem integrable_volterraAngularJoint {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    Integrable (volterraAngularJoint g ν)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 Real.pi))) := by
  have hconst : IntegrableOn (fun _θ : ℝ => (2 : ℝ)) (Ioc 0 Real.pi) := integrableOn_const (by simp)
  apply ((integrable_shiftedHankelSource_weight g hY).norm.mul_prod hconst).mono'
    (continuous_volterraAngularJoint g hY ν).aestronglyMeasurable
  exact Eventually.of_forall (fun qθ => by
    change ‖volterraAngularJoint g ν qθ‖ ≤ ‖(qθ.1 : ℂ) * shiftedHankelSource g qθ.1‖ * 2
    rw [volterraAngularJoint, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_mehlerComplexAngle_le_two hν _ _) (norm_nonneg _))

set_option maxHeartbeats 800000 in
theorem sameSignVolterraKTransform_eq_angular_double {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    sameSignVolterraKTransform g hY ν =
      ((1 / 2 : ℂ) * (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹) *
        ∫ q : ℝ in Ioi 0, ∫ θ : ℝ in Ioc 0 Real.pi, volterraAngularJoint g ν (q, θ) := by
  rw [sameSignVolterraKTransform_eq_angular g hY hν]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q _
  dsimp only [volterraAngularJoint]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceTransform.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.BesselTransform Erdos287.DoubleHeight
  Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
theorem sameSignVolterraKTransform_eq_orderSource {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    sameSignVolterraKTransform g hY ν =
      ((1 / 2 : ℂ) * (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹) * complexOrderSource g ν := by
  rw [sameSignVolterraKTransform_eq_angular g hY hν]
  simp only [mehlerComplexAngle_eq_sourceWeight, shiftedHankelSource, hankelShiftRadius]
  change ((1 / 2 : ℂ) * (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹) *
      (∫ q : ℝ in Ioi 0, ((q : ℂ) * hankelSourceTransform g (Real.sqrt (1 + q ^ 2))) *
        ∫ θ : ℝ in 0..Real.pi, sourceMehlerWeight ν (q * Real.cos θ)) = _
  rw [DoubleHeight.sourceHankel_mehlerPolar g hY hν]
  rfl

set_option maxHeartbeats 800000 in
theorem sameSignVolterraKTransform_eq_nAtiveDI {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {t : ℂ} (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    sameSignVolterraKTransform g hY (2 * Complex.I * t) =
      -sameSignTransform g.physical t / (2 * Complex.cosh ((Real.pi : ℂ) * t)) := by
  have hb : |(2 * Complex.I * t).re| < 1 := by
    have hh := hν
    change -(1 / 2 : ℝ) < (2 * Complex.I * t).re ∧ (2 * Complex.I * t).re < 1 / 2 at hh
    exact abs_lt.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [sameSignVolterraKTransform_eq_orderSource g hY hb]
  have hd := sameSignTransform_eq_neg_complexOrderSource g hY ht hν hs
  have hsource : complexOrderSource g (2 * Complex.I * t) = -sameSignTransform g.physical t := by
    linear_combination hd
  rw [hsource, show (Real.pi : ℂ) * (2 * Complex.I * t) / 2 = ((Real.pi : ℂ) * t) * Complex.I by ring,
    Complex.cos_mul_I]
  ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceRegular.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology FourierTransform


set_option maxHeartbeats 800000 in
lemma complexOrderSource_imag_eq_neg_nAtiveDI {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (t : ℝ) :
    complexOrderSource g (2 * Complex.I * (t : ℂ)) = -sameSignTransform g.physical (t : ℂ) := by
  have hYp : 0 < Y := hY
  have hb : |(2 * Complex.I * (t : ℂ)).re| ≤ 1 := by norm_num [Complex.mul_re, Complex.mul_im]
  have hfreq : Real.pi * (t / Real.pi) = t := by field_simp
  have hf := cosineHeatProfile_fourier g hY (t / Real.pi)
  rw [cosineHeatProfile_fourier_cosine g hYp, hfreq] at hf
  have hs : complexOrderSource g (2 * Complex.I * (t : ℂ)) = 2 * realOrderCosineAverage g t := by
    rw [complexOrderSource_eq_cosh g hYp hb, realOrderCosineAverage]
    refine congrArg (HMul.hMul _) ?_
    apply setIntegral_congr_fun measurableSet_Ici
    intro u _
    dsimp only
    congr 1
    rw [show (2 * Complex.I * (t : ℂ)) * (u : ℂ) = (((2 * t * u : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I]
  exact hs.trans hf

set_option maxHeartbeats 800000 in
theorem sameSignVolterraKTransform_eq_regular {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (t : ℝ) :
    sameSignVolterraKTransform g hY (2 * Complex.I * (t : ℂ)) =
      -sameSignTransform g.physical (t : ℂ) / (2 * (Real.cosh (Real.pi * t) : ℂ)) := by
  have hb : |(2 * Complex.I * (t : ℂ)).re| < 1 := by
    norm_num [Complex.mul_re, Complex.mul_im]
  rw [sameSignVolterraKTransform_eq_orderSource g _ hb,
    complexOrderSource_imag_eq_neg_nAtiveDI g hY t,
    show (Real.pi : ℂ) * (2 * Complex.I * (t : ℂ)) / 2 =
      (((Real.pi * t : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.cos_mul_I, ← Complex.ofReal_cosh]
  ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignCutoffKScalar.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (physicalLogCutoff measurable_physicalLogCutoff norm_physicalLogCutoff_le_one
  physicalLogCutoff_tendsto)


set_option maxHeartbeats 800000 in
lemma integrable_sameSignVolterraKTransform {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {ν : ℂ} (hν : |ν.re| < 1) :
    IntegrableOn (fun p : ℝ => (sameSignVolterraSource g ha p / (p : ℂ)) * Erdos287.BesselTransform.K ν p)
      (Ioi 0) := by
  apply (integrable_volterraKSourceJoint g ha hν).integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  rw [sameSignVolterraSource_eq_mul_quotient, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),
    Erdos287.BesselTransform.K, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  unfold volterraKSourceJoint Erdos287.BesselTransform.kIntegrand
  ring

set_option maxHeartbeats 800000 in
def cutoffVolterraKTransform {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (R : ℝ) (ν : ℂ) : ℂ :=
  ∫ p : ℝ in Ioi 0, (cutoffVolterraSource g ha R p / (p : ℂ)) * Erdos287.BesselTransform.K ν p

set_option maxHeartbeats 800000 in
lemma cutoffVolterraKIntegrand_eq {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (R p : ℝ) (ν : ℂ) :
    (cutoffVolterraSource g ha R p / (p : ℂ)) * Erdos287.BesselTransform.K ν p =
      physicalLogCutoff R p * ((sameSignVolterraSource g ha p / (p : ℂ)) * Erdos287.BesselTransform.K ν p) := by
  unfold cutoffVolterraSource
  ring

set_option maxHeartbeats 800000 in
lemma integrable_cutoffVolterraKTransform {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    (R : ℝ) {ν : ℂ} (hν : |ν.re| < 1) :
    IntegrableOn (fun p : ℝ => (cutoffVolterraSource g ha R p / (p : ℂ)) * Erdos287.BesselTransform.K ν p)
      (Ioi 0) := by
  simp_rw [cutoffVolterraKIntegrand_eq]
  exact (integrable_sameSignVolterraKTransform g ha hν).bdd_mul
    (measurable_physicalLogCutoff R).aestronglyMeasurable
    (Eventually.of_forall (norm_physicalLogCutoff_le_one R))

set_option maxHeartbeats 800000 in
theorem cutoffVolterraKTransform_tendsto {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {ν : ℂ} (hν : |ν.re| < 1) :
    Tendsto (fun R : ℝ => cutoffVolterraKTransform g ha R ν) atTop
      (𝓝 (sameSignVolterraKTransform g ha ν)) := by
  have hi := integrable_sameSignVolterraKTransform g ha hν
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ => ‖(sameSignVolterraSource g ha p / (p : ℂ)) * Erdos287.BesselTransform.K ν p‖)
  · exact Eventually.of_forall (fun R => (integrable_cutoffVolterraKTransform g ha R hν).aestronglyMeasurable)
  · exact Eventually.of_forall (fun R => Eventually.of_forall (fun p => by
      rw [cutoffVolterraKIntegrand_eq, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_physicalLogCutoff_le_one R p)))
  · exact hi.norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have hh := (physicalLogCutoff_tendsto hp).mul_const
      ((sameSignVolterraSource g ha p / (p : ℂ)) * Erdos287.BesselTransform.K ν p)
    simpa only [cutoffVolterraKIntegrand_eq, one_mul] using hh

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignCutoffExceptionalBound.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
theorem norm_cutoffVolterraKTransform_exceptional_pole {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    (R : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 2) :
    ‖cutoffVolterraKTransform g hY R (((2 * r : ℝ) : ℂ))‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) * Real.pi) /
        (4 * (1 / 4 - r ^ 2)) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY)
  have hC : 0 ≤ C := apply_nonneg _ _
  have hβ : 2 * r < 1 := by linarith
  have hi := (integrable_realK_order (by positivity : 0 ≤ 2 * r) hβ).const_mul C
  have hEig : 0 < 1 / 4 - r ^ 2 := by nlinarith [sq_nonneg r]
  have hm : (∫ p : ℝ in Ioi 0, SpectralKernel.K (2 * r) p) =
      Real.pi / (2 * Real.cos (Real.pi * r)) := by
    rw [integral_realK_order (by positivity : 0 ≤ 2 * r) hβ,
      show Real.pi * (2 * r) / 2 = Real.pi * r by ring]
  calc
    _ ≤ ∫ p : ℝ in Ioi 0, C * SpectralKernel.K (2 * r) p := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      rw [cutoffVolterraKIntegrand_eq, sameSignVolterraSource_eq_mul_quotient,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'), norm_mul, norm_mul,
        BesselTransform.K_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (SpectralKernel.K_pos (2 * r) hp)]
      have hQ := SchwartzMap.norm_le_seminorm ℂ (sameSignVolterraQuotientSchwartz g hY) p
      have hχ := norm_physicalLogCutoff_le_one R p
      exact (mul_le_mul hχ (mul_le_mul_of_nonneg_right hQ (SpectralKernel.K_pos _ hp).le)
        (mul_nonneg (norm_nonneg _) (SpectralKernel.K_pos _ hp).le) zero_le_one).trans_eq (one_mul _)
    _ = C * Real.pi / (2 * Real.cos (Real.pi * r)) := by rw [integral_const_mul, hm]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (mul_nonneg hC Real.pi_pos.le) (by positivity)
      nlinarith [cos_pi_exceptional_lower hr hr']

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceProfileBounds.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287.SpectralResolution
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (spectralOrder kTestIntegrand norm_complexifyProfile_le norm_kProfile_le_of_re_bound)


variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 800000 in
lemma integrable_volterraQuotient_realK {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    IntegrableOn (fun x : ℝ => ‖sameSignVolterraQuotientSchwartz g ha x‖ * Erdos287.SpectralKernel.K β x)
      (Ioi 0) := by
  have hν : |(β : ℂ).re| < 1 := by simpa only [Complex.ofReal_re, abs_of_nonneg hβ0] using hβ
  have hi := (integrable_volterraKSourceJoint g ha hν).integral_prod_left.norm
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  have he : (∫ v : ℝ in Ioi 0, volterraKSourceJoint g ha (β : ℂ) (p, v)) =
      sameSignVolterraQuotientSchwartz g ha p * Erdos287.BesselTransform.K (β : ℂ) p := by
    rw [Erdos287.BesselTransform.K, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v _
    unfold volterraKSourceJoint Erdos287.BesselTransform.kIntegrand
    ring
  rw [he, norm_mul, Erdos287.BesselTransform.K_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Erdos287.SpectralKernel.K_pos β hp)]

set_option maxHeartbeats 800000 in
lemma norm_source_kTestIntegrand_le (p : C(KSpace, ℝ)) {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {β x : ℝ} (hx : 0 < x) (hβ : 0 ≤ β)
    (hbound : ∀ r : KSpace, |(spectralOrder (p r)).re| ≤ β) :
    ‖kTestIntegrand p (sameSignVolterraSource g ha) x‖ ≤
      ‖sameSignVolterraQuotientSchwartz g ha x‖ * Erdos287.SpectralKernel.K β x := by
  have hk := (norm_complexifyProfile_le (Erdos287.KuznetsovRadial.kProfile p x)).trans
    (norm_kProfile_le_of_re_bound p hx hβ hbound)
  rw [kTestIntegrand, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hx),
    sameSignVolterraSource_eq_mul_quotient, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  calc
    _ ≤ (1 / x) * (x * ‖sameSignVolterraQuotientSchwartz g ha x‖ * Erdos287.SpectralKernel.K β x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (by positivity)) (by positivity)
    _ = _ := by field_simp

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignCutoffKProfile.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.SpectralResolution Erdos287.BesselTransform
  Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 800000 in
theorem integrable_source_kTestIntegrand (p : C(KSpace, ℝ)) {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hbound : ∀ r : KSpace, |(spectralOrder (p r)).re| ≤ β) :
    IntegrableOn (kTestIntegrand p (sameSignVolterraSource g hY)) (Ioi 0) := by
  haveI : SecondCountableTopologyEither ℝ C(KSpace, ℂ) := secondCountableTopologyEither_of_left ℝ C(KSpace, ℂ)
  apply (integrable_volterraQuotient_realK g hY hβ0 hβ).mono'
    ((continuousOn_kTestIntegrand_positive p (sameSignVolterraSource_contDiff g hY).continuous).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_source_kTestIntegrand_le p g hY hx hβ0 hbound

set_option maxHeartbeats 800000 in
lemma kTestIntegrand_cutoffVolterraSource (p : C(KSpace, ℝ)) {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    (R x : ℝ) :
    kTestIntegrand p (cutoffVolterraSource g hY R) x =
      physicalLogCutoff R x • kTestIntegrand p (sameSignVolterraSource g hY) x := by
  apply ContinuousMap.ext
  intro r
  simp only [kTestIntegrand, cutoffVolterraSource, ContinuousMap.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
lemma integrable_cutoff_kTestIntegrand (p : C(KSpace, ℝ)) {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (kTestIntegrand p (cutoffVolterraSource g hY R)) (Ioi 0) :=
  integrable_kTestIntegrand p (cutoffVolterraSource_contDiff g hY hR).continuous
    (Real.exp_pos _) (fun x hx => cutoffVolterraSource_support g hY hR hx)

set_option maxHeartbeats 800000 in
theorem kTestProfile_cutoffVolterraSource_tendsto (p : C(KSpace, ℝ)) {Y Y' : ℝ}
    (g : WinTest Y Y') (hY : 0 < Y) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hbound : ∀ r : KSpace, |(spectralOrder (p r)).re| ≤ β) :
    Tendsto (fun R : ℝ => kTestProfile p (cutoffVolterraSource g hY R)) atTop
      (𝓝 (kTestProfile p (sameSignVolterraSource g hY))) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => ‖sameSignVolterraQuotientSchwartz g hY x‖ * SpectralKernel.K β x)
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact (integrable_cutoff_kTestIntegrand p g hY hR).aestronglyMeasurable
  · apply Eventually.of_forall
    intro R
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [kTestIntegrand_cutoffVolterraSource, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_physicalLogCutoff_le_one R x)).trans
      (norm_source_kTestIntegrand_le p g hY hx hβ0 hbound)
  · exact integrable_volterraQuotient_realK g hY hβ0 hβ
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hh := (physicalLogCutoff_tendsto hx).smul_const (kTestIntegrand p (sameSignVolterraSource g hY) x)
    simpa only [kTestIntegrand_cutoffVolterraSource, one_smul] using hh

set_option maxHeartbeats 800000 in
theorem source_kTestProfile_apply (p : C(KSpace, ℝ)) {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hbound : ∀ r : KSpace, |(spectralOrder (p r)).re| ≤ β) (r : KSpace) :
    kTestProfile p (sameSignVolterraSource g hY) r =
      sameSignVolterraKTransform g hY (spectralOrder (p r)) := by
  rw [kTestProfile, ContinuousMap.integral_apply (integrable_source_kTestIntegrand p g hY hβ0 hβ hbound)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [kTestIntegrand, sameSignVolterraKTransform, ContinuousMap.smul_apply,
    complexifyProfile_apply, kProfile_apply p hx r, K_spectralOrder_real, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceSpectralCutoff.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.BesselTransform Erdos287.SpectralResolution
  Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 800000 in
lemma diTestProfile_cutoffVolterraSource_apply (q : C(KSpace, ℝ)) {Y Y' : ℝ}
    (g : WinTest Y Y') (hY : 0 < Y) {R : ℝ} (hR : 0 < R) (r : KSpace) :
    diTestProfile q (cutoffVolterraSource g hY R) r =
      2 * cutoffVolterraKTransform g hY R (2 * spectralOrder (q r)) := by
  rw [diTestProfile_apply q (cutoffVolterraSource_contDiff g hY hR).continuous
    (Real.exp_pos _) (fun x hx => cutoffVolterraSource_support g hY hR hx)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro p _
  exact mul_comm _ _

set_option maxHeartbeats 800000 in
theorem diTestProfile_cutoffVolterraSource_pointwise (q : C(KSpace, ℝ)) {Y Y' : ℝ}
    (g : WinTest Y Y') (hY : 0 < Y) (r : KSpace) (hr : 0 < q r) :
    Tendsto (fun R : ℝ => diTestProfile q (cutoffVolterraSource g hY R) r) atTop
      (𝓝 (2 * sameSignVolterraKTransform g hY (2 * spectralOrder (q r)))) := by
  have ht := (cutoffVolterraKTransform_tendsto g hY (spectralOrder_two_re_lt_one hr)).const_mul 2
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact (diTestProfile_cutoffVolterraSource_apply q g hY hR r).symm

set_option maxHeartbeats 800000 in
lemma norm_cutoffVolterraKTransform_imaginary {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    (R t : ℝ) :
    ‖cutoffVolterraKTransform g hY R ((t : ℂ) * Complex.I)‖ ≤
      SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) * Real.pi / 2 := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY)
  have hC : 0 ≤ C := apply_nonneg _ _
  calc
    _ ≤ ∫ p : ℝ in Ioi 0, C * SpectralKernel.K 0 p := by
      apply norm_integral_le_of_norm_le ((integrable_realK_order (by norm_num) (by norm_num)).const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      rw [cutoffVolterraKIntegrand_eq, sameSignVolterraSource_eq_mul_quotient,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'), norm_mul, norm_mul]
      have hk : ‖BesselTransform.K ((t : ℂ) * Complex.I) p‖ ≤ SpectralKernel.K 0 p :=
        norm_K_le_realK_of_re_bound hp le_rfl (by norm_num [Complex.mul_re])
      have hQ := SchwartzMap.norm_le_seminorm ℂ (sameSignVolterraQuotientSchwartz g hY) p
      have hχ := norm_physicalLogCutoff_le_one R p
      calc
        _ ≤ 1 * (C * SpectralKernel.K 0 p) :=
          mul_le_mul hχ (mul_le_mul hQ hk (norm_nonneg _) hC) (by positivity) zero_le_one
        _ = _ := one_mul _
    _ = _ := by rw [integral_const_mul, integral_realK_order (by norm_num) (by norm_num)]; norm_num; ring

set_option maxHeartbeats 800000 in
theorem norm_diTestProfile_cutoffVolterraSource (q : C(KSpace, ℝ)) {Y Y' : ℝ}
    (g : WinTest Y Y') (hY : 0 < Y) {R : ℝ} (hR : 0 < R) (r : KSpace) (hr : 0 < q r) :
    ‖diTestProfile q (cutoffVolterraSource g hY R) r‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) * Real.pi) *
        (1 + (q r)⁻¹) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY)
  have hC : 0 ≤ C := apply_nonneg _ _
  rw [diTestProfile_cutoffVolterraSource_apply q g hY hR r, norm_mul]
  norm_num only [Complex.norm_ofNat]
  rcases le_total (q r) (1 / 4) with h | h
  · have hs : Real.sqrt (1 / 4 - q r) < 1 / 2 := by
      nlinarith [Real.sq_sqrt (sub_nonneg.mpr h), Real.sqrt_nonneg (1 / 4 - q r)]
    have hh := norm_cutoffVolterraKTransform_exceptional_pole g hY R (Real.sqrt_nonneg _) hs
    rw [spectralOrder_of_le h]
    have he : 2 * (Real.sqrt (1 / 4 - q r) : ℂ) = (((2 * Real.sqrt (1 / 4 - q r) : ℝ) : ℂ)) := by push_cast; rfl
    rw [he, Real.sq_sqrt (sub_nonneg.mpr h), sub_sub_cancel] at *
    have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)
    have hq : 0 ≤ (q r)⁻¹ := inv_nonneg.mpr hr.le
    calc
      _ ≤ 2 * (C * Real.pi / (4 * q r)) := hh'
      _ = C * Real.pi * ((q r)⁻¹ / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [spectralOrder_of_ge h, show 2 * ((Real.sqrt (q r - 1 / 4) : ℂ) * Complex.I) =
      (((2 * Real.sqrt (q r - 1 / 4) : ℝ) : ℂ)) * Complex.I by push_cast; ring]
    have hh := mul_le_mul_of_nonneg_left
      (norm_cutoffVolterraKTransform_imaginary g hY R (2 * Real.sqrt (q r - 1 / 4)))
      (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ ≤ 2 * (C * Real.pi / 2) := hh
      _ = C * Real.pi := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [inv_nonneg.mpr hr.le])

section MatrixLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 800000 in
theorem sameSignSource_cutoff_matrix_tendsto (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (u v : H)
    (hu : Integrable (fun t : spectrum ℝ M => (t : ℝ)⁻¹) (scalarMeasure M hM u))
    (hv : Integrable (fun t : spectrum ℝ M => (t : ℝ)⁻¹) (scalarMeasure M hM v))
    (hpu : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM u, 0 < (t : ℝ))
    (hpv : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM v, 0 < (t : ℝ)) :
    Tendsto (fun R : ℝ => Inner.inner ℂ u (complexContinuousCalculus M hM
      (diTestProfile (operatorCoordinate M) (cutoffVolterraSource g hY R)) v)) atTop
      (𝓝 (spectrumMatrixSpectralIntegral M hM
        (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ))) u v)) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) * Real.pi
  apply tendsto_complexContinuousCalculus_pairing_of_dominated_pair M hM u v
    (fun R => diTestProfile (operatorCoordinate M) (cutoffVolterraSource g hY R))
    (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
    (fun t => C * (1 + (t : ℝ)⁻¹))
  · exact ((integrable_const (1 : ℝ)).add hu).const_mul C
  · exact ((integrable_const (1 : ℝ)).add hv).const_mul C
  · filter_upwards [eventually_gt_atTop 0] with R hR
    filter_upwards [hpu] with t ht
    exact norm_diTestProfile_cutoffVolterraSource (operatorCoordinate M) g hY hR t ht
  · filter_upwards [eventually_gt_atTop 0] with R hR
    filter_upwards [hpv] with t ht
    exact norm_diTestProfile_cutoffVolterraSource (operatorCoordinate M) g hY hR t ht
  · filter_upwards [hpu] with t ht
    exact diTestProfile_cutoffVolterraSource_pointwise (operatorCoordinate M) g hY t ht
  · filter_upwards [hpv] with t ht
    exact diTestProfile_cutoffVolterraSource_pointwise (operatorCoordinate M) g hY t ht

end MatrixLimit

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceRadialCutoff.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.SpectralResolution Erdos287.SpectralProbe
  Erdos287.MaassPoincare Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology NNReal


set_option maxHeartbeats 800000 in
theorem sameSignSource_band_columns_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0) :
    Tendsto (fun R : ℝ => Inner.inner ℂ (bandCoefficientVector hN T I a hn0)
      (complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (diTestProfile (operatorCoordinate (bandLaplacian hN T)) (cutoffVolterraSource g hY R))
          (bandCoefficientVector hN T J b hm0))) atTop
      (𝓝 (spectrumMatrixSpectralIntegral (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
        (bandCoefficientVector hN T I a hn0) (bandCoefficientVector hN T J b hm0))) := by
  have h₁ := bandCoefficientVector_inverseMoment_positive hN hT I a hn0
  have h₂ := bandCoefficientVector_inverseMoment_positive hN hT J b hm0
  exact sameSignSource_cutoff_matrix_tendsto _ _ g hY _ _ h₁.1 h₂.1 h₁.2 h₂.2

set_option maxHeartbeats 800000 in
theorem sameSignSource_mixed_band_columns_tendsto {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) {T : ℝ} (hT : 0 ≤ T) {Y Y' : ℝ}
    (g : WinTest Y Y') (hY : 0 < Y) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0) :
    Tendsto (fun R : ℝ => Inner.inner ℂ (CuspTransport.unitary w hu
      (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) T))
          (cutoffVolterraSource g hY R)) (bandCoefficientVector (Nat.mul_pos hu hv) T J b hm0))) atTop
      (𝓝 (spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos hu hv) T)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
        (CuspTransport.unitary w hu (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0))
        (bandCoefficientVector (Nat.mul_pos hu hv) T J b hm0))) := by
  have h₁ := bandCoefficientVector_inverseMoment_positive (Nat.mul_pos hu hv) hT I a hn0
  have h₂ := bandCoefficientVector_inverseMoment_positive (Nat.mul_pos hu hv) hT J b hm0
  have hm := band_scalarMeasure_unitary w hu hv T (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
    _ (bandCoefficientVector_projection (Nat.mul_pos hu hv) T I a hn0)
  change scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T) _
      (CuspTransport.unitary w hu (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0)) =
    scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T) _
      (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0) at hm
  apply sameSignSource_cutoff_matrix_tendsto
  · rw [hm]
    exact h₁.1
  · exact h₂.1
  · rw [hm]
    exact h₁.2
  · exact h₂.2

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignOrdinarySourceGeometry.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.DoubleHeight Erdos287.MaassPoincare
  Erdos287.HolomorphicPoincare Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
theorem ordinary_source_geometry_tendsto {N : ℕ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Tendsto (fun R : ℝ => ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') (Real.exp_pos (-2 * R))
        (sameSignVolterraTransform (cutoffVolterraSource g hY R))) atTop
      (𝓝 (∑' q : Modulus N, ordinaryLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
  let X := 4 * Real.pi * Real.sqrt ((n : ℝ) * m)
  let C := sameSignVolterraLinearBudget g hY X
  have hC : 0 ≤ C := sameSignVolterraLinearBudget_nonneg g hY X
  have hlim : Tendsto (fun R : ℝ => ∑' q : Modulus N,
      ordinaryLinearGeometricTerm n m (sameSignVolterraTransform (cutoffVolterraSource g hY R)) q) atTop
      (𝓝 (∑' q : Modulus N, ordinaryLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
    apply tendsto_tsum_of_dominated_convergence (summable_ordinaryLinearGeometricMajorant n m C)
    · intro q
      exact ((sameSignVolterraTransform_cutoffVolterraSource_tendsto g hY
        (ordinaryPhysicalArgument_pos (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q)).const_smul
          (1 / (q.val : ℝ) : ℝ)).const_mul _
    · apply Eventually.of_forall
      intro R q
      apply norm_ordinaryLinearGeometricTerm_le hn hm hC
      intro x hx hxX
      convert norm_sameSignVolterraTransform_cutoffVolterraSource_le g hY R hx hxX using 1
      dsimp only [C, sameSignVolterraLinearBudget]
      ring
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  symm
  apply ordinaryPhysicalGeometricSum_eq_tsum_of_zero hn hm (Real.exp_pos (-2 * R))
  intro x hx hxl
  exact sameSignVolterraTransform_zero_of_small
    (fun p hp => cutoffVolterraSource_support g hY hR hp) hx hxl

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignOrdinaryNeumannSplit.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.DoubleHeight Erdos287.MaassPoincare
  Erdos287.HolomorphicPoincare Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
lemma ordinaryLinearGeometricTerm_neumann_eq {N : ℕ} {Y Y' : ℝ}
    (g : WinTest Y Y') (n m : ℕ) (q : Modulus N) :
    ordinaryLinearGeometricTerm n m (fun x => neumannProjection g x) q =
      ∑' k : ℕ, neumannArithmeticTerm g n m k q := by
  rw [ordinaryLinearGeometricTerm, star_kloostermanSum]
  have harg : (ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q : ℂ) =
      ((4 * Real.pi * Real.sqrt ((n : ℝ) * m) : ℂ) / (q.val : ℂ)) := by
    simp only [ordinaryPhysicalArgument, Int.natAbs_natCast, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  rw [harg, neumannProjection]
  simp_rw [neumannArithmeticTerm]
  rw [tsum_mul_left]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  ring

set_option maxHeartbeats 800000 in
theorem summable_ordinaryLinearGeometricTerm_neumann {N : ℕ}
    {Y Y' : ℝ} (g : WinTest Y Y') (n m : ℕ) (hm : 0 < m) :
    Summable (fun q : Modulus N => ordinaryLinearGeometricTerm n m (fun x => neumannProjection g x) q) := by
  have hs := (summable_norm_neumannArithmeticTerm g (N := N) n m hm).of_norm
  simpa only [Prod.swap, ← ordinaryLinearGeometricTerm_neumann_eq g n m] using hs.prod_symm.prod

set_option maxHeartbeats 800000 in
lemma summable_ordinaryLinearGeometricTerm_physical {N : ℕ}
    {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Summable (fun q : Modulus N => ordinaryLinearGeometricTerm n m g.physical q) := by
  classical
  let hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  apply summable_of_ne_finset_zero (s := ordinaryPhysicalModuli N hn0 hm0 hY)
  intro q hq
  have hx : ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q < Y :=
    lt_of_not_ge (fun h => hq ((mem_ordinaryPhysicalModuli_iff hn0 hm0 hY q).mpr h))
  have hz : g.physical (ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q) = 0 := by
    by_contra h
    exact (not_le_of_gt hx) (SpectralProbe.logTest_physical_support g hY h).1
  simp only [ordinaryLinearGeometricTerm, hz, smul_zero, mul_zero]

set_option maxHeartbeats 800000 in
theorem ordinary_neumann_complement_geometry_eq {N : ℕ} [NeZero N] {Y Y' : ℝ}
    (g : WinTest Y Y') (hY : 0 < Y) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (if n = m then hankelSourceTransform g 1 / (2 * Real.pi : ℂ) else 0) +
      (∑' q : Modulus N, ordinaryLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q) =
      ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') hY g.physical -
          neumannHolomorphicSpectrum g N n m := by
  have hG := summable_ordinaryLinearGeometricTerm_physical (N := N) g hY hn hm
  have hN := summable_ordinaryLinearGeometricTerm_neumann (N := N) g n m hm
  have he (q : Modulus N) : ordinaryLinearGeometricTerm n m
      (fun x => g.physical x - neumannProjection g x) q =
      ordinaryLinearGeometricTerm n m g.physical q -
        ordinaryLinearGeometricTerm n m (fun x => neumannProjection g x) q := by
    simp only [ordinaryLinearGeometricTerm, smul_sub, mul_sub]
  have hphys : (∑' q : Modulus N, ordinaryLinearGeometricTerm n m g.physical q) =
      ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') hY g.physical := by
    symm
    apply ordinaryPhysicalGeometricSum_eq_tsum_of_zero hn hm hY
    intro x hx hxl
    by_contra hn
    exact (not_le_of_gt hxl) (SpectralProbe.logTest_physical_support g hY hn).1
  have hneu : (∑' q : Modulus N, ordinaryLinearGeometricTerm n m (fun x => neumannProjection g x) q) =
      ∑' q : Modulus N, kloostermanSum q.val n m / (q.val : ℂ) *
        neumannProjection g (((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℂ) / (q.val : ℂ)) := by
    apply tsum_congr
    intro q
    rw [ordinaryLinearGeometricTerm_neumann_eq, neumannProjection, ← tsum_mul_left]
    rfl
  simp_rw [he]
  rw [hG.tsum_sub hN, hphys, hneu, neumannHolomorphicSpectrum_eq g hn hm,
    neumannDiagonal_eq_hankelSource]
  by_cases hnm : n = m <;> simp only [hnm, ↓reduceIte] <;> ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceOrdinaryLimits.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology ComplexConjugate


set_option maxHeartbeats 800000 in
theorem sameSignSource_diBandPairing_tendsto_of_cutoff_trace {N : ℕ} (hN : 0 < N)
    {Y Y' sourceR : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ sourceR)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => cutoffBandPairing hN (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR) D)
      atTop (𝓝 (G D))) (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => diBandPairing hN (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR)) atTop (𝓝 L) := by
  let E₁ := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2
  let R : ℕ → ℝ := fun j =>
    ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  have hR0 : 0 < sourceR := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, (cutoffVolterraSource g hY sourceR) x ≠ 0 → Real.exp (-2 * sourceR) ≤ x ∧ x ≤ Real.exp (2 * sourceR) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => cutoffBandPairing hN (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR))
    (fun j : ℕ => diBandPairing hN (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR)) G L R 1
  · intro j
    exact cutoffBandPairing_tendsto hN (j : ℝ) I J a b hn0 hm0 hφ
      (Real.exp_pos _) hcut
  · exact hG
  · exact hL
  · have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun j : ℕ => (j : ℝ) - 1 / 4) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 4 : ℝ)) hnat
    have hden : Tendsto (fun j : ℕ => 1 + Real.sqrt ((j : ℝ) - 1 / 4)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp harg)
    have hh := (((tendsto_const_nhds (x := sameSignCutoffFifthBudget g hY)).div_atTop hden).mul_const
      (Real.exp 301000)).pow 2 |>.mul_const E₁ |>.mul_const E₂
    simpa only [R, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  · intro j hj k hjk D hD
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact sameSignSource_cutoffBandPairing_uniform_tail hN (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) g hY hR hD I J a b hP hQ hn0 hm0 hnP hmQ

set_option maxHeartbeats 800000 in
theorem sameSignSource_ordinary_singleton_di_tendsto_of_cutoff_trace {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {Y Y' sourceR : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ sourceR) (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => Inner.inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) (cutoffVolterraSource g hY sourceR) D)
        (bandRadialCoefficient hN (j : ℝ) n hn))) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => Inner.inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) (cutoffVolterraSource g hY sourceR))
        (bandRadialCoefficient hN (j : ℝ) n hn))) atTop (𝓝 L) := by
  classical
  have hnI : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hn
  have hmI : ∀ k ∈ ({m} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hm
  have hnP : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hmP : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hboundn : ∀ k ∈ ({n} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hboundm : ∀ k ∈ ({m} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hh := sameSignSource_diBandPairing_tendsto_of_cutoff_trace hN g hY hR {m} {n}
    (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn G L
    (fun D hD => by
      simpa only [cutoffBandPairing, map_one,
        bandCoefficientVector_singleton _ _ m hm hmI,
        bandCoefficientVector_singleton _ _ n hn hnI] using hG D hD) hL
  simpa only [diBandPairing, map_one,
    bandCoefficientVector_singleton _ _ m hm hmI,
    bandCoefficientVector_singleton _ _ n hn hnI] using hh

set_option maxHeartbeats 800000 in
theorem sameSignSource_diBandPairing_uniform_tail {N : ℕ} (hN : 0 < N) {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y Y' R : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ R)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖diBandPairing hN U I J a b hn0 hm0 (cutoffVolterraSource g hY R) -
      diBandPairing hN T I J a b hn0 hm0 (cutoffVolterraSource g hY R)‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, cutoffVolterraSource g hY R x ≠ 0 →
      Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  have h₁ := cutoffBandPairing_tendsto hN U I J a b hn0 hm0 hφ (Real.exp_pos _) hcut
  have h₂ := cutoffBandPairing_tendsto hN T I J a b hn0 hm0 hφ (Real.exp_pos _) hcut
  apply le_of_tendsto ((h₁.sub h₂).norm.pow 2)
  filter_upwards [eventually_ge_atTop 1] with D hD
  exact sameSignSource_cutoffBandPairing_uniform_tail hN hT hTU g hY hR hD
    I J a b hP hQ hn0 hm0 hnP hmQ

set_option maxHeartbeats 800000 in
def sameSignSourceOrdinaryMatrixPairing {N : ℕ} (hN : 0 < N) (U : ℝ) {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U)
    (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
    (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)
    (bandCoefficientVector hN U J (fun m => conj (b m)) hm0)

set_option maxHeartbeats 800000 in
theorem sameSignSource_ordinaryMatrixPairing_tendsto_of_source_trace {N : ℕ} (hN : 0 < N)
    {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ R, 1 ≤ R → Tendsto (fun j : ℕ => diBandPairing hN (j : ℝ)
      I J a b hn0 hm0 (cutoffVolterraSource g hY R)) atTop (𝓝 (G R)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => sameSignSourceOrdinaryMatrixPairing hN (j : ℝ) g hY I J a b hn0 hm0)
      atTop (𝓝 L) := by
  let E₁ := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2
  let tail : ℕ → ℝ := fun j =>
    ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => diBandPairing hN (j : ℝ) I J a b hn0 hm0 ∘ cutoffVolterraSource g hY)
    (fun j : ℕ => sameSignSourceOrdinaryMatrixPairing hN (j : ℝ) g hY I J a b hn0 hm0) G L tail 1
  · intro j
    exact sameSignSource_band_columns_tendsto hN (by positivity : (0 : ℝ) ≤ j)
      g hY I J (fun n => conj (a n)) (fun m => conj (b m)) hn0 hm0
  · exact hG
  · exact hL
  · have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun j : ℕ => (j : ℝ) - 1 / 4) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 4 : ℝ)) hnat
    have hden : Tendsto (fun j : ℕ => 1 + Real.sqrt ((j : ℝ) - 1 / 4)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp harg)
    have hh := (((tendsto_const_nhds (x := sameSignCutoffFifthBudget g hY)).div_atTop hden).mul_const
      (Real.exp 301000)).pow 2 |>.mul_const E₁ |>.mul_const E₂
    simpa only [tail, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  · intro j hj k hjk R hR
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact sameSignSource_diBandPairing_uniform_tail hN (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) g hY hR I J a b hP hQ hn0 hm0 hnP hmQ

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignOrdinarySourceTrace.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.DoubleHeight Erdos287.MaassPoincare
  Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology ContDiff


set_option maxHeartbeats 800000 in
theorem nAtiveDI_ordinary_sameSign_source_cutoff_trace {N : ℕ} (hN : 0 < N)
    {n m : ℤ} (hn : 0 < n) (hm : 0 < m) {Y Y' R : ℝ}
    (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ R) :
    Tendsto (fun j : ℕ => Inner.inner ℂ (bandRadialCoefficient hN (j : ℝ) m (ne_of_gt hm))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) (cutoffVolterraSource g hY R))
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 ((if n = m then ordinarySameSignCutoffDiagonal (cutoffVolterraSource g hY R) else 0) +
        ordinaryPhysicalGeometricSum N (ne_of_gt hn) (ne_of_gt hm) (Real.exp_pos (-2 * R))
          (sameSignVolterraTransform (cutoffVolterraSource g hY R)))) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hlU : Real.exp (-2 * R) ≤ Real.exp (2 * R) := Real.exp_le_exp.mpr (by linarith)
  have hφ := cutoffVolterraSource_contDiff g hY hR0
  have hcut : ∀ P, cutoffVolterraSource g hY R P ≠ 0 →
      Real.exp (-2 * R) ≤ P ∧ P ≤ Real.exp (2 * R) :=
    fun P hP => cutoffVolterraSource_support g hY hR0 hP
  apply sameSignSource_ordinary_singleton_di_tendsto_of_cutoff_trace hN n m
    (ne_of_gt hn) (ne_of_gt hm) g hY hR
    (fun D => (if n = m then ordinarySameSignCutoffDiagonal (cutoffVolterraSource g hY R) else 0) +
      ordinarySameSignCutoffGeometricSum N (ne_of_gt hn) (ne_of_gt hm)
        (Real.exp_pos (-2 * R)) (cutoffVolterraSource g hY R) D)
  · intro D hD
    exact nAtiveDI_ordinary_sameSign_cutoff_trace hN hn hm hφ
      (Real.exp_pos (-2 * R)) hlU (zero_lt_one.trans_le hD) hcut
  · exact tendsto_const_nhds.add (ordinarySameSignCutoffGeometricSum_tendsto N
      (ne_of_gt hn) (ne_of_gt hm) hφ (Real.exp_pos (-2 * R)) hcut)

set_option maxHeartbeats 800000 in
theorem ordinarySameSignCutoffDiagonal_source_tendsto {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Tendsto (fun R : ℝ => ordinarySameSignCutoffDiagonal (cutoffVolterraSource g hY R)) atTop
      (𝓝 (hankelSourceTransform g 1 / (2 * Real.pi : ℂ))) := by
  have ht := (integral_cutoffVolterraSource_tendsto g hY).const_smul (1 / (2 * Real.pi) : ℝ)
  have he (z : ℂ) : (1 / (2 * Real.pi) : ℝ) • z = z / (2 * Real.pi : ℂ) := by
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  simpa only [ordinarySameSignCutoffDiagonal, he] using ht

set_option maxHeartbeats 800000 in
theorem nAtive_sameSign_ordinary_source_matrix_trace {N : ℕ} (hN : 0 < N)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Tendsto (fun j : ℕ => spectrumMatrixSpectralIntegral (bandLaplacian hN (j : ℝ))
      (bandLaplacian_isSelfAdjoint hN (j : ℝ))
      (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
      (bandRadialCoefficient hN (j : ℝ) m (by exact_mod_cast hm.ne'))
      (bandRadialCoefficient hN (j : ℝ) n (by exact_mod_cast hn.ne'))) atTop
      (𝓝 ((if n = m then hankelSourceTransform g 1 / (2 * Real.pi : ℂ) else 0) +
        ∑' q : Modulus N, ordinaryLinearGeometricTerm n m
          (fun x => g.physical x - neumannProjection g x) q)) := by
  classical
  let hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnI : ∀ k ∈ ({(n : ℤ)} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    exact hn0
  have hmI : ∀ k ∈ ({(m : ℤ)} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    exact hm0
  have hnP : (0 : ℝ) < n := by exact_mod_cast hn
  have hmP : (0 : ℝ) < m := by exact_mod_cast hm
  have hboundn : ∀ k ∈ ({(n : ℤ)} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    simp only [Int.natAbs_natCast]
    linarith
  have hboundm : ∀ k ∈ ({(m : ℤ)} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    simp only [Int.natAbs_natCast]
    linarith
  have ht := sameSignSource_ordinaryMatrixPairing_tendsto_of_source_trace hN g hY
    {(m : ℤ)} {(n : ℤ)} (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn
    (fun R : ℝ => (if n = m then ordinarySameSignCutoffDiagonal (cutoffVolterraSource g hY R) else 0) +
      ordinaryPhysicalGeometricSum N hn0 hm0 (Real.exp_pos (-2 * R))
        (sameSignVolterraTransform (cutoffVolterraSource g hY R)))
    ((if n = m then hankelSourceTransform g 1 / (2 * Real.pi : ℂ) else 0) +
      ∑' q : Modulus N, ordinaryLinearGeometricTerm n m (fun x => g.physical x - neumannProjection g x) q)
    (fun R hR => by
      simpa only [diBandPairing, map_one, Int.natCast_inj,
        bandCoefficientVector_singleton _ _ (m : ℤ) hm0 hmI,
        bandCoefficientVector_singleton _ _ (n : ℤ) hn0 hnI] using
          nAtiveDI_ordinary_sameSign_source_cutoff_trace hN
            (by exact_mod_cast hn : (0 : ℤ) < n) (by exact_mod_cast hm : (0 : ℤ) < m) g hY hR)
    (by
      apply Tendsto.add _ (ordinary_source_geometry_tendsto hn hm g hY)
      by_cases hnm : n = m
      · simpa only [hnm, ↓reduceIte] using ordinarySameSignCutoffDiagonal_source_tendsto g hY
      · simp only [hnm, ↓reduceIte]
        exact tendsto_const_nhds)
  simpa only [sameSignSourceOrdinaryMatrixPairing, map_one,
    bandCoefficientVector_singleton _ _ (m : ℤ) hm0 hmI,
    bandCoefficientVector_singleton _ _ (n : ℤ) hn0 hnI] using ht

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/InverseMaassDict.lean (this project)
section
namespace BlueMod.FI.InvMaass

noncomputable section

open MeasureTheory Set Filter
open Erdos287.MaassPoincare (MixedModulus Modulus mixedKloostermanSum mixedRealModulus kloostermanSum)
open Erdos287.KuznetsovRadial (ordinaryLinearGeometricTerm mixedLinearGeometricTerm ordinaryPhysicalArgument)
open Erdos287.DoubleHeight (mixedPhysicalArgument)


set_option maxHeartbeats 800000 in
lemma S_swap (N : ℕ) [NeZero N] (x y : ZMod N) (W : (ZMod N)ˣ) :
    BlueMod.S N x (y * W) = BlueMod.S N y (x * W) := by
  unfold BlueMod.S
  apply Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft W))
  intro u
  congr 1
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, Units.val_mul, mul_inv_rev, inv_inv]
  linear_combination (-(x * (u : ZMod N))) * Units.mul_inv W

set_option maxHeartbeats 800000 in
lemma kl_pos (N : ℕ) [NeZero N] (R m j : ℕ) (W : (ZMod N)ˣ) (hW : (R : ZMod N) * W = 1) :
    star (kloostermanSum N (j : ℤ) ((m : ℤ) * (((W : ZMod N).val : ℕ) : ℤ))) = klR R m ((1 : ℤ) * j) N := by
  have hk : kloostermanSum N (j : ℤ) ((m : ℤ) * (((W : ZMod N).val : ℕ) : ℤ)) =
      BlueMod.S N (j : ZMod N) ((m : ZMod N) * (W : ZMod N)) := by
    unfold kloostermanSum BlueMod.S
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  unfold klR
  rw [dif_neg (NeZero.ne N), hk, Exc.TraceDictAux.S_star_self, S_swap, ZMod.inv_eq_of_mul_eq_one N _ _ hW]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 800000 in
lemma kl_ord (c : ℕ) [NeZero c] (m j : ℕ) :
    star (kloostermanSum c (j : ℤ) (m : ℤ)) = klR 1 m ((1 : ℤ) * j) c := by
  have hk : kloostermanSum c (j : ℤ) (m : ℤ) =
      BlueMod.S c (j : ZMod c) ((m : ZMod c) * ((1 : (ZMod c)ˣ) : ZMod c)) := by
    unfold kloostermanSum BlueMod.S
    simp only [Units.val_one, mul_one, Int.cast_natCast]
  unfold klR
  rw [dif_neg (NeZero.ne c), hk, Exc.TraceDictAux.S_star_self, S_swap, Nat.cast_one, ZMod.inv_one]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 800000 in
lemma oarg {m j : ℕ} (q : Modulus 1) :
    ordinaryPhysicalArgument (j : ℤ) (m : ℤ) q = xarg 1 m j q.val := by
  unfold ordinaryPhysicalArgument xarg
  rw [Int.natAbs_natCast, Int.natAbs_natCast, Nat.cast_one, Real.sqrt_one, mul_one,
    mul_comm ((j : ℕ) : ℝ) ((m : ℕ) : ℝ)]

set_option maxHeartbeats 800000 in
lemma marg {R m j : ℕ} (q : MixedModulus R 1) :
    mixedPhysicalArgument (j : ℤ) (m : ℤ) q = xarg R m j q.val := by
  unfold mixedPhysicalArgument mixedRealModulus xarg
  rw [Int.natAbs_natCast, Int.natAbs_natCast, one_mul, mul_comm ((j : ℕ) : ℝ) ((m : ℕ) : ℝ),
    mul_comm (Real.sqrt (R : ℝ)) ((q.val : ℕ) : ℝ)]

set_option maxHeartbeats 800000 in
lemma ordTerm_eq {m j : ℕ} (F F' : ℝ → ℂ) (q : Modulus 1)
    (hF : F (xarg 1 m j q.val) = F' (xarg 1 m j q.val)) :
    ordinaryLinearGeometricTerm j m F q = geoTerm 1 1 m j F' q.val := by
  have hq0 : q.val ≠ 0 := by have := q.property.1; omega
  have : NeZero q.val := ⟨hq0⟩
  unfold ordinaryLinearGeometricTerm geoTerm
  rw [if_pos ⟨hq0, Nat.coprime_one_right _⟩, Complex.real_smul, ← mul_assoc, kl_ord, oarg, hF]
  simp only [Nat.cast_one, Real.sqrt_one, mul_one]

set_option maxHeartbeats 800000 in
lemma mixTerm_eq {R m j : ℕ} (F F' : ℝ → ℂ) (q : MixedModulus R 1)
    (hF : F (xarg R m j q.val) = F' (xarg R m j q.val)) :
    mixedLinearGeometricTerm j m F q = geoTerm 1 R m j F' q.val := by
  have hq0 : q.val ≠ 0 := by have := q.property.1; omega
  have hcop : q.val.Coprime R := by
    have h := Nat.isCoprime_iff_coprime.mp q.property.2
    rw [one_mul] at h
    exact h.symm
  have hW : ((R : ℕ) : ZMod (1 * q.val)) *
      (((ZMod.unitOfIsCoprime (R : ℤ) q.property.2)⁻¹ : (ZMod (1 * q.val))ˣ) : ZMod (1 * q.val)) = 1 := by
    have h := Units.mul_inv (ZMod.unitOfIsCoprime (R : ℤ) q.property.2)
    rwa [ZMod.coe_unitOfIsCoprime, Int.cast_natCast] at h
  have hk : star (mixedKloostermanSum q (m : ℤ) (j : ℤ)) = klR R m ((1 : ℤ) * j) q.val :=
    calc star (mixedKloostermanSum q (m : ℤ) (j : ℤ))
        = klR R m ((1 : ℤ) * j) (1 * q.val) := kl_pos (1 * q.val) R m j _ hW
      _ = klR R m ((1 : ℤ) * j) q.val := by rw [one_mul q.val]
  unfold mixedLinearGeometricTerm geoTerm
  rw [if_pos ⟨hq0, hcop⟩, Complex.real_smul, ← mul_assoc, hk, marg, hF, ← KuzOpp.weight_eq_mixed q]

set_option maxHeartbeats 800000 in
lemma geoTerm_ne_zero {s : ℤ} {R m j c : ℕ} {F : ℝ → ℂ} (h : geoTerm s R m j F c ≠ 0) :
    c ≠ 0 ∧ c.Coprime R := by
  unfold geoTerm at h
  by_contra hc
  exact h (if_neg hc)

set_option maxHeartbeats 800000 in
theorem dict_ord_col {m j : ℕ} (hm : 0 < m) (hj : 0 < j) (F F' : ℝ → ℂ)
    (hFF : ∀ x : ℝ, 0 < x → F x = F' x) :
    ∑' q : Modulus 1, ordinaryLinearGeometricTerm j m F q = geoJ 1 1 m j F' := by
  have hT : ∀ q : Modulus 1, ordinaryLinearGeometricTerm j m F q = geoTerm 1 1 m j F' q.val := by
    intro q
    have hq0 : q.val ≠ 0 := by have := q.property.1; omega
    exact ordTerm_eq F F' q (hFF _ (xarg_pos Nat.one_pos hm hj hq0))
  rw [tsum_congr hT, geoJ_eq_tsum]
  apply Function.Injective.tsum_eq (g := fun q : Modulus 1 => q.val) Subtype.val_injective
  intro c hc
  have h := geoTerm_ne_zero hc
  exact ⟨⟨c, Nat.pos_of_ne_zero h.1, one_dvd c⟩, rfl⟩

set_option maxHeartbeats 800000 in
theorem dict_mix_col {R m j : ℕ} (hR : 0 < R) (hm : 0 < m) (hj : 0 < j) (F F' : ℝ → ℂ)
    (hFF : ∀ x : ℝ, 0 < x → F x = F' x) :
    ∑' q : MixedModulus R 1, mixedLinearGeometricTerm j m F q = geoJ 1 R m j F' := by
  have hT : ∀ q : MixedModulus R 1, mixedLinearGeometricTerm j m F q = geoTerm 1 R m j F' q.val := by
    intro q
    have hq0 : q.val ≠ 0 := by have := q.property.1; omega
    exact mixTerm_eq F F' q (hFF _ (xarg_pos hR hm hj hq0))
  rw [tsum_congr hT, geoJ_eq_tsum]
  apply Function.Injective.tsum_eq (g := fun q : MixedModulus R 1 => q.val) Subtype.val_injective
  intro c hc
  have h := geoTerm_ne_zero hc
  have hpos : 0 < 1 * c := by have := Nat.pos_of_ne_zero h.1; omega
  have hcop : IsCoprime (R : ℤ) ((1 * c : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime, one_mul]
    exact h.2.symm
  exact ⟨⟨c, hpos, hcop⟩, rfl⟩

set_option maxHeartbeats 800000 in
theorem hankel_diag {a b : ℝ} (g : BlueMod.CRK.WinTest a b) :
    BlueMod.SearsW.KuznetsovRadial.hankelSourceTransform g 1 / (2 * Real.pi : ℂ) = diagHol g.physical := by
  have h := BlueMod.SearsW.KuznetsovRadial.neumannDiagonal_eq_hankelSource g
  have h2 : BlueMod.SearsW.KuznetsovRadial.hankelSourceTransform g 1 / (2 * Real.pi : ℂ) =
      -BlueMod.SearsW.KuznetsovRadial.neumannDiagonal g := by
    rw [h]; ring
  rw [h2]
  unfold BlueMod.SearsW.KuznetsovRadial.neumannDiagonal BlueMod.SearsW.KuznetsovRadial.neumannPeterssonWeight
    diagHol
  rw [← tsum_neg, ← tsum_mul_left]
  congr 1
  funext k
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [pow_mul, neg_sq, Complex.I_sq, pow_succ]
  field_simp

set_option maxHeartbeats 800000 in
theorem sears_eq (φ : SlabTest) {x : ℝ} (hx : 0 < x) :
    φ.toWin.physical x - BlueMod.SearsW.KuznetsovRadial.neumannProjection φ.toWin (x : ℂ) = searsPart φ.f x := by
  have h := BlueMod.SearsW.KuznetsovRadial.physical_eq_neumann_add_searsInverse φ.toWin φ.ha hx
  have hS : BlueMod.SearsW.KuznetsovRadial.sameSignSearsInverse φ.toWin x = searsPart φ.f x := by
    simp only [BlueMod.SearsW.KuznetsovRadial.sameSignSearsInverse,
      BlueMod.SearsW.KuznetsovRadial.sameSignSearsWeight, φ.toWin_physical, searsPart, searsWeight]
  rw [h, hS]
  ring

end

end BlueMod.FI.InvMaass
end

