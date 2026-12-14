import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 13 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/BesselConnection/ArgumentDerivatives.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

open BesselTransform

def firstIntegrand (ν : ℂ) (x v : ℝ) : ℂ := -(Real.cosh v : ℂ) * kIntegrand ν x v
def secondIntegrand (ν : ℂ) (x v : ℝ) : ℂ := (Real.cosh v : ℂ) ^ 2 * kIntegrand ν x v
def firstDerivative (ν : ℂ) (x : ℝ) : ℂ := ∫ v in Ici (0 : ℝ), firstIntegrand ν x v
def secondDerivative (ν : ℂ) (x : ℝ) : ℂ := ∫ v in Ici (0 : ℝ), secondIntegrand ν x v

lemma cosh_abs_order (r v : ℝ) : Real.cosh (|r| * v) = Real.cosh (r * v) := by
  rw [← Real.cosh_abs (|r| * v), ← Real.cosh_abs (r * v), abs_mul, abs_mul, abs_abs]

lemma norm_kIntegrand_le_absOrder (ν : ℂ) (x v : ℝ) :
    ‖kIntegrand ν x v‖ ≤ SpectralKernel.integrand |ν.re| x v := by
  simpa only [SpectralKernel.integrand, cosh_abs_order] using norm_kIntegrand_le ν x v

lemma norm_firstIntegrand_le (ν : ℂ) {a x v : ℝ} (hax : a ≤ x) (hv : 0 ≤ v) :
    ‖firstIntegrand ν x v‖ ≤ SpectralKernel.integrand (|ν.re| + 1) a v := by
  have h := SpectralKernel.firstIntegrand_majorant (abs_nonneg ν.re) hax hv
  rw [firstIntegrand, norm_mul, norm_neg, Complex.norm_of_nonneg (Real.cosh_pos v).le]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_kIntegrand_le_absOrder ν x v)
    (Real.cosh_pos v).le)
  simpa only [SpectralKernel.firstIntegrand, abs_mul, abs_neg,
    abs_of_pos (Real.cosh_pos v), abs_of_nonneg (SpectralKernel.integrand_nonneg _ _ _)] using h

lemma norm_secondIntegrand_le (ν : ℂ) {a x v : ℝ} (hax : a ≤ x) (hv : 0 ≤ v) :
    ‖secondIntegrand ν x v‖ ≤ SpectralKernel.integrand (|ν.re| + 2) a v := by
  have h := SpectralKernel.secondIntegrand_majorant (abs_nonneg ν.re) hax hv
  rw [secondIntegrand, norm_mul, norm_pow, Complex.norm_of_nonneg (Real.cosh_pos v).le]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_kIntegrand_le_absOrder ν x v)
    (sq_nonneg (Real.cosh v)))
  simpa only [SpectralKernel.secondIntegrand, abs_mul, abs_pow,
    abs_of_pos (Real.cosh_pos v), abs_of_nonneg (SpectralKernel.integrand_nonneg _ _ _)] using h

lemma continuous_firstIntegrand (ν : ℂ) (x : ℝ) : Continuous (firstIntegrand ν x) := by
  unfold firstIntegrand kIntegrand
  fun_prop

lemma continuous_secondIntegrand (ν : ℂ) (x : ℝ) : Continuous (secondIntegrand ν x) := by
  unfold secondIntegrand kIntegrand
  fun_prop

lemma integrable_firstIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (firstIntegrand ν x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand (|ν.re| + 1) hx).mono'
    (continuous_firstIntegrand ν x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  exact norm_firstIntegrand_le ν le_rfl hv

lemma integrable_secondIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (secondIntegrand ν x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand (|ν.re| + 2) hx).mono'
    (continuous_secondIntegrand ν x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  exact norm_secondIntegrand_le ν le_rfl hv

lemma hasDerivAt_kIntegrand_argument (ν : ℂ) (x v : ℝ) :
    HasDerivAt (fun x => kIntegrand ν x v) (firstIntegrand ν x v) x := by
  have hd := ((((hasDerivAt_id x).mul_const (Real.cosh v)).neg.exp).ofReal_comp).mul_const
    (Complex.cosh (ν * (v : ℂ)))
  convert! hd using 1
  · funext s
    simp only [kIntegrand, Pi.neg_apply, id_eq, neg_mul]
  · simp only [firstIntegrand, kIntegrand, Pi.neg_apply, id_eq, neg_mul,
      one_mul, Complex.ofReal_mul, Complex.ofReal_neg]
    ring

lemma hasDerivAt_firstIntegrand_argument (ν : ℂ) (x v : ℝ) :
    HasDerivAt (fun x => firstIntegrand ν x v) (secondIntegrand ν x v) x := by
  have hd := (hasDerivAt_kIntegrand_argument ν x v).const_mul (-(Real.cosh v : ℂ))
  convert! hd using 1
  simp only [firstIntegrand, secondIntegrand]
  ring

theorem hasDerivAt_K (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (K ν) (firstDerivative ν x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun x v => kIntegrand ν x v)
    (F' := fun x v => firstIntegrand ν x v)
    (bound := SpectralKernel.integrand (|ν.re| + 1) (x / 2)) hn
    (Eventually.of_forall (fun s => (continuous_kIntegrand ν s).aestronglyMeasurable))
    (integrable_kIntegrand ν hx) (continuous_firstIntegrand ν x).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv s hs
      exact norm_firstIntegrand_le ν hs.1 hv)
    (SpectralKernel.integrable_integrand (|ν.re| + 1) (by positivity))
    (Eventually.of_forall (fun v s _ => hasDerivAt_kIntegrand_argument ν s v))
  exact h.2

theorem hasDerivAt_firstDerivative (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (firstDerivative ν) (secondDerivative ν x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun x v => firstIntegrand ν x v)
    (F' := fun x v => secondIntegrand ν x v)
    (bound := SpectralKernel.integrand (|ν.re| + 2) (x / 2)) hn
    (Eventually.of_forall (fun s => (continuous_firstIntegrand ν s).aestronglyMeasurable))
    (integrable_firstIntegrand ν hx) (continuous_secondIntegrand ν x).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv s hs
      exact norm_secondIntegrand_le ν hs.1 hv)
    (SpectralKernel.integrable_integrand (|ν.re| + 2) (by positivity))
    (Eventually.of_forall (fun v s _ => hasDerivAt_firstIntegrand_argument ν s v))
  exact h.2

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/OrderAnalytic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

open BesselTransform

def orderIntegrand (ν : ℂ) (x v : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh v) : ℂ) * Complex.sinh (ν * (v : ℂ)) * (v : ℂ)

lemma norm_sinh_le_real_cosh (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.cosh z.re := by
  rw [Complex.sinh, Real.cosh_eq, norm_div]
  norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [Complex.norm_exp, Complex.neg_re] using norm_sub_le (Complex.exp z) (Complex.exp (-z))

lemma hasDerivAt_kIntegrand_order (ν : ℂ) (x v : ℝ) :
    HasDerivAt (fun ν => kIntegrand ν x v) (orderIntegrand ν x v) ν := by
  have hd := ((Complex.hasDerivAt_cosh (ν * (v : ℂ))).comp ν
    ((hasDerivAt_id ν).mul_const (v : ℂ))).const_mul
    (Real.exp (-x * Real.cosh v) : ℂ)
  convert! hd using 1
  simp only [one_mul, orderIntegrand]
  ring

lemma orderIntegrand_ball_bound {ν₀ ν : ℂ} (hν : ν ∈ Metric.closedBall ν₀ 1)
    (x : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ‖orderIntegrand ν x v‖ ≤ 2 * SpectralKernel.integrand (|ν₀.re| + 2) x v := by
  have hr : |ν.re| ≤ |ν₀.re| + 1 := by
    have hd : ‖ν - ν₀‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hν
    have hr' := (Complex.abs_re_le_norm (ν - ν₀)).trans hd
    simp only [Complex.sub_re] at hr'
    calc
      |ν.re| = |ν.re - ν₀.re + ν₀.re| := by congr 1; ring
      _ ≤ |ν.re - ν₀.re| + |ν₀.re| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hcosh : Real.cosh (ν.re * v) ≤ Real.exp ((|ν₀.re| + 1) * v) := by
    calc
      _ = Real.cosh (|ν.re| * v) := by rw [← Real.cosh_abs (ν.re * v), abs_mul, abs_of_nonneg hv]
      _ ≤ Real.exp (|ν.re| * v) :=
        SpectralKernel.cosh_le_exp_of_nonneg (mul_nonneg (abs_nonneg _) hv)
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr hv)
  have hmajor : Real.cosh (ν.re * v) * v ≤ 2 * Real.cosh ((|ν₀.re| + 2) * v) := by
    calc
      _ ≤ Real.exp ((|ν₀.re| + 1) * v) * Real.exp v := by
        apply mul_le_mul hcosh (by linarith [Real.add_one_le_exp v]) hv (Real.exp_pos _).le
      _ = Real.exp ((|ν₀.re| + 2) * v) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-((|ν₀.re| + 2) * v))]
  rw [orderIntegrand, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
  have hs := norm_sinh_le_real_cosh (ν * (v : ℂ))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hs
  have h1 := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-x * Real.cosh v)).le
  have h2 := mul_le_mul_of_nonneg_right h1 hv
  have h3 := mul_le_mul_of_nonneg_left hmajor (Real.exp_pos (-x * Real.cosh v)).le
  dsimp only [SpectralKernel.integrand]
  nlinarith only [h2, h3]

theorem hasDerivAt_K_order (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => K z x) (∫ v in Ici (0 : ℝ), orderIntegrand ν x v) ν := by
  have hn : Metric.closedBall ν 1 ∈ 𝓝 ν := Metric.closedBall_mem_nhds _ (by norm_num)
  have hm : AEStronglyMeasurable (orderIntegrand ν x) (volume.restrict (Ici 0)) := by
    apply Continuous.aestronglyMeasurable
    unfold orderIntegrand
    fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ)))
    (F := fun z v => kIntegrand z x v) (F' := fun z v => orderIntegrand z x v)
    (bound := fun v => 2 * SpectralKernel.integrand (|ν.re| + 2) x v) hn
    (Eventually.of_forall (fun z => (continuous_kIntegrand z x).aestronglyMeasurable))
    (integrable_kIntegrand ν hx) hm ?_
    ((SpectralKernel.integrable_integrand (|ν.re| + 2) hx).const_mul 2)
    (Eventually.of_forall (fun v z _ => hasDerivAt_kIntegrand_order z x v))
  · exact h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    exact fun z hz => orderIntegrand_ball_bound hz x hv

theorem differentiable_K_order {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun ν => K ν x) :=
  fun ν => (hasDerivAt_K_order ν hx).differentiableAt

theorem analyticOnNhd_K_order {x : ℝ} (hx : 0 < x) :
    AnalyticOnNhd ℂ (fun ν => K ν x) univ :=
  (differentiable_K_order hx).differentiableOn.analyticOnNhd isOpen_univ

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/DerivativeOrderAnalytic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

open BesselTransform

def firstOrderIntegrand (ν : ℂ) (x v : ℝ) : ℂ :=
  -(Real.cosh v : ℂ) * orderIntegrand ν x v

lemma firstOrderIntegrand_ball_bound {ν₀ ν : ℂ} (hν : ν ∈ Metric.closedBall ν₀ 1)
    (x : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ‖firstOrderIntegrand ν x v‖ ≤ 2 * SpectralKernel.integrand (|ν₀.re| + 3) x v := by
  have hb := orderIntegrand_ball_bound hν x hv
  have hc := SpectralKernel.firstIntegrand_majorant
    (show 0 ≤ |ν₀.re| + 2 by positivity) (le_refl x) hv
  rw [firstOrderIntegrand, norm_mul, norm_neg, Complex.norm_of_nonneg (Real.cosh_pos v).le]
  have hm := mul_le_mul_of_nonneg_left hb (Real.cosh_pos v).le
  have hc' : Real.cosh v * SpectralKernel.integrand (|ν₀.re| + 2) x v ≤
      SpectralKernel.integrand (|ν₀.re| + 3) x v := by
    simpa only [SpectralKernel.firstIntegrand, abs_mul, abs_neg,
      abs_of_pos (Real.cosh_pos v), abs_of_nonneg (SpectralKernel.integrand_nonneg _ _ _),
      show |ν₀.re| + 2 + 1 = |ν₀.re| + 3 by ring] using hc
  nlinarith only [hm, hc']

lemma hasDerivAt_firstIntegrand_order (ν : ℂ) (x v : ℝ) :
    HasDerivAt (fun z => firstIntegrand z x v) (firstOrderIntegrand ν x v) ν :=
  (hasDerivAt_kIntegrand_order ν x v).const_mul (-(Real.cosh v : ℂ))

theorem hasDerivAt_firstDerivative_order (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => firstDerivative z x)
      (∫ v in Ici (0 : ℝ), firstOrderIntegrand ν x v) ν := by
  have hn : Metric.closedBall ν 1 ∈ 𝓝 ν := Metric.closedBall_mem_nhds _ (by norm_num)
  have hm : AEStronglyMeasurable (firstOrderIntegrand ν x) (volume.restrict (Ici 0)) := by
    apply Continuous.aestronglyMeasurable
    unfold firstOrderIntegrand orderIntegrand
    fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ)))
    (F := fun z v => firstIntegrand z x v) (F' := fun z v => firstOrderIntegrand z x v)
    (bound := fun v => 2 * SpectralKernel.integrand (|ν.re| + 3) x v) hn
    (Eventually.of_forall (fun z => (continuous_firstIntegrand z x).aestronglyMeasurable))
    (integrable_firstIntegrand ν hx) hm ?_
    ((SpectralKernel.integrable_integrand (|ν.re| + 3) hx).const_mul 2)
    (Eventually.of_forall (fun v z _ => hasDerivAt_firstIntegrand_order z x v))
  · exact h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    exact fun z hz => firstOrderIntegrand_ball_bound hz x hv

theorem differentiable_firstDerivative_order {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun ν => firstDerivative ν x) :=
  fun ν => (hasDerivAt_firstDerivative_order ν hx).differentiableAt

theorem analyticOnNhd_firstDerivative_order {x : ℝ} (hx : 0 < x) :
    AnalyticOnNhd ℂ (fun ν => firstDerivative ν x) univ :=
  (differentiable_firstDerivative_order hx).differentiableOn.analyticOnNhd isOpen_univ

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselTransform/KODE.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def kBoundary (y x v : ℝ) : ℝ :=
  Real.exp (-x * Real.cosh v) *
    (-y * Real.sin (y * v) + x * Real.sinh v * Real.cos (y * v))

def kODEIntegrand (y x v : ℝ) : ℝ :=
  -(y ^ 2) * kCosine0 y x v -
    (x ^ 2 * kCosine2 y x v + x * kCosine1 y x v - x ^ 2 * kCosine0 y x v)

lemma hasDerivAt_kBoundary (y x v : ℝ) :
    HasDerivAt (kBoundary y x) (kODEIntegrand y x v) v := by
  have hE := ((Real.hasDerivAt_cosh v).const_mul (-x)).exp
  have hSin := ((hasDerivAt_id v).const_mul y).sin
  have hCos := ((hasDerivAt_id v).const_mul y).cos
  have hB := (hSin.const_mul (-y)).add (((Real.hasDerivAt_sinh v).mul hCos).const_mul x)
  convert! hE.mul hB using 1
  · funext s
    simp only [kBoundary, id_eq, Pi.mul_apply, Pi.add_apply]
    ring
  · simp only [kODEIntegrand, kCosine0, kCosine1, kCosine2, id_eq, mul_one, Pi.mul_apply, Pi.add_apply]
    rw [Real.cosh_sq]
    ring

lemma abs_sinh_le_cosh (v : ℝ) : |Real.sinh v| ≤ Real.cosh v := by
  have h₁ : 0 ≤ Real.cosh v + Real.sinh v := by rw [Real.cosh_add_sinh]; positivity
  have h₂ : 0 ≤ Real.cosh v - Real.sinh v := by rw [Real.cosh_sub_sinh]; positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_kBoundary_le {x : ℝ} (hx : 0 < x) (y v : ℝ) :
    |kBoundary y x v| ≤ (|y| + x * Real.cosh v) * Real.exp (-x * Real.cosh v) := by
  have hs : |-y * Real.sin (y * v)| ≤ |y| := by
    rw [abs_mul, abs_neg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (y * v)) (abs_nonneg y)
  have hc : |x * Real.sinh v * Real.cos (y * v)| ≤ x * Real.cosh v := by
    rw [abs_mul, abs_mul, abs_of_pos hx]
    calc
      _ ≤ (x * Real.cosh v) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (abs_sinh_le_cosh v) hx.le)
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [kBoundary, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hb := (abs_add_le _ _).trans (add_le_add hs hc)
  have hm := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-x * Real.cosh v)).le
  nlinarith

lemma tendsto_cosh_atTop_local : Tendsto Real.cosh atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2 * b)))] with v hv
  have hhalf : Real.exp v / 2 ≤ Real.cosh v := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-v)]
  linarith

lemma tendsto_kBoundary_atTop {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Tendsto (kBoundary y x) atTop (𝓝 0) := by
  have hu : Tendsto (fun v : ℝ ↦ x * Real.cosh v) atTop atTop :=
    Tendsto.const_mul_atTop hx tendsto_cosh_atTop_local
  have h₀ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hu).const_mul |y|
  have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu
  have hsum : Tendsto (fun v : ℝ ↦ (|y| + x * Real.cosh v) * Real.exp (-x * Real.cosh v))
      atTop (𝓝 0) := by
    convert h₀.add h₁ using 1
    · funext v
      simp only [Function.comp_apply, pow_one]
      ring
    · norm_num
  apply squeeze_zero_norm _ hsum
  intro v
  simpa only [Real.norm_eq_abs] using abs_kBoundary_le hx y v

lemma integrable_kODEIntegrand (y : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (kODEIntegrand y x) (Ici 0) := by
  have h₀ := integrable_kCosine0 y hx
  have h₁ := integrable_kCosine1 y hx
  have h₂ := integrable_kCosine2 y hx
  exact (h₀.const_mul (-(y ^ 2))).sub (((h₂.const_mul (x ^ 2)).add (h₁.const_mul x)).sub
    (h₀.const_mul (x ^ 2)))

theorem kCosine_bessel_equation (y : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * kCosineDeriv2 y x + x * kCosineDeriv y x + (y ^ 2 - x ^ 2) * kCosine y x = 0 := by
  have hi₀ := integrable_kCosine0 y hx
  have hi₁ := integrable_kCosine1 y hx
  have hi₂ := integrable_kCosine2 y hx
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := 0) (fun v _ ↦ hasDerivAt_kBoundary y x v)
    ((integrable_kODEIntegrand y hx).mono_set Ioi_subset_Ici_self) (tendsto_kBoundary_atTop hx y)
  simp only [kBoundary, Real.cosh_zero, mul_zero, Real.sin_zero, Real.sinh_zero, Real.cos_zero,
    zero_mul, mul_one, add_zero, sub_zero] at h
  rw [← integral_Ici_eq_integral_Ioi] at h
  change (∫ v in Ici (0 : ℝ), -(y ^ 2) * kCosine0 y x v -
    (x ^ 2 * kCosine2 y x v + x * kCosine1 y x v - x ^ 2 * kCosine0 y x v)) = 0 at h
  have hAdd : Integrable (fun v ↦ x ^ 2 * kCosine2 y x v + x * kCosine1 y x v) (volume.restrict (Ici 0)) := by
    convert! (hi₂.const_mul (x ^ 2)).add (hi₁.const_mul x) using 1
  have hSub : Integrable (fun v ↦ x ^ 2 * kCosine2 y x v + x * kCosine1 y x v - x ^ 2 * kCosine0 y x v) (volume.restrict (Ici 0)) := by
    convert! hAdd.sub (hi₀.const_mul (x ^ 2)) using 1
  rw [integral_sub (hi₀.const_mul (-(y ^ 2))) hSub,
    integral_sub hAdd (hi₀.const_mul (x ^ 2)),
    integral_add (hi₂.const_mul (x ^ 2)) (hi₁.const_mul x),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h
  change -(y ^ 2) * kCosine y x -
    (x ^ 2 * kCosineDeriv2 y x + x * kCosineDeriv y x - x ^ 2 * kCosine y x) = 0 at h
  nlinarith

def kLog (y u : ℝ) : ℝ := kCosine y (Real.exp u)
def kLogDeriv (y u : ℝ) : ℝ := Real.exp u * kCosineDeriv y (Real.exp u)

lemma hasDerivAt_kLog (y u : ℝ) : HasDerivAt (kLog y) (kLogDeriv y u) u := by
  convert! (hasDerivAt_kCosine y (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u) using 1
  dsimp [kLogDeriv]
  ring

theorem hasDerivAt_kLogDeriv (y u : ℝ) :
    HasDerivAt (kLogDeriv y) ((Real.exp u ^ 2 - y ^ 2) * kLog y u) u := by
  have h := (Real.hasDerivAt_exp u).mul
    ((hasDerivAt_kCosineDeriv y (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u))
  change HasDerivAt (fun s : ℝ ↦ Real.exp s * kCosineDeriv y (Real.exp s)) _ u
  convert! h using 1
  have hODE := kCosine_bessel_equation y (Real.exp_pos u)
  dsimp [kLog]
  nlinarith

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselConnection/DifferentialEquation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

open BesselTransform

def boundary (ν : ℂ) (x v : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh v) : ℂ) *
    (ν * Complex.sinh (ν * (v : ℂ)) +
      (x : ℂ) * (Real.sinh v : ℂ) * Complex.cosh (ν * (v : ℂ)))

def equationIntegrand (ν : ℂ) (x v : ℝ) : ℂ :=
  ν ^ 2 * kIntegrand ν x v -
    ((x : ℂ) ^ 2 * secondIntegrand ν x v +
      (x : ℂ) * firstIntegrand ν x v - (x : ℂ) ^ 2 * kIntegrand ν x v)

set_option maxHeartbeats 1000000 in
lemma hasDerivAt_boundary (ν : ℂ) (x v : ℝ) :
    HasDerivAt (boundary ν x) (equationIntegrand ν x v) v := by
  have hE := (((Real.hasDerivAt_cosh v).const_mul (-x)).exp).ofReal_comp
  have hV := (hasDerivAt_id v).ofReal_comp.const_mul ν
  have hS := (Complex.hasDerivAt_sinh (ν * (v : ℂ))).comp v hV
  have hC := (Complex.hasDerivAt_cosh (ν * (v : ℂ))).comp v hV
  have hB := (hS.const_mul ν).add
    ((((Real.hasDerivAt_sinh v).ofReal_comp).mul hC).const_mul (x : ℂ))
  have hcosh : (Real.cosh v : ℂ) ^ 2 = 1 + (Real.sinh v : ℂ) ^ 2 := by
    exact_mod_cast (Real.cosh_sq v).trans (add_comm _ _)
  convert! hE.mul hB using 1
  · funext s
    simp only [boundary, Function.comp_apply, id_eq, Pi.mul_apply, Pi.add_apply]
    ring
  · simp only [equationIntegrand, firstIntegrand, secondIntegrand, kIntegrand,
      Function.comp_apply, id_eq, Pi.mul_apply, Pi.add_apply,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
    rw [hcosh]
    ring

lemma norm_boundary_le (ν : ℂ) {x v : ℝ} (hx : 0 < x) (hv : 0 ≤ v) :
    ‖boundary ν x v‖ ≤
      ‖ν‖ * SpectralKernel.integrand |ν.re| x v +
        x * SpectralKernel.integrand (|ν.re| + 1) x v := by
  have hs := norm_sinh_le_real_cosh (ν * (v : ℂ))
  have hc := norm_cosh_le_real_cosh (ν * (v : ℂ))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← cosh_abs_order ν.re v] at hs hc
  have hvh := abs_sinh_le_cosh v
  have hprod := SpectralKernel.cosh_mul_le_cosh_add hv (mul_nonneg (abs_nonneg ν.re) hv)
  have hprod' : Real.cosh v * Real.cosh (|ν.re| * v) ≤
      Real.cosh ((|ν.re| + 1) * v) := by convert! hprod using 1; congr 1; ring
  have hn1 : ‖ν * Complex.sinh (ν * (v : ℂ))‖ ≤ ‖ν‖ * Real.cosh (|ν.re| * v) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg ν)
  have hn2 : ‖(x : ℂ) * (Real.sinh v : ℂ) * Complex.cosh (ν * (v : ℂ))‖ ≤
      x * Real.cosh ((|ν.re| + 1) * v) := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hx.le, Complex.norm_real,
      Real.norm_eq_abs]
    have hm := mul_le_mul hvh hc (norm_nonneg _) (Real.cosh_pos v).le
    exact (by nlinarith only [mul_le_mul_of_nonneg_left (hm.trans hprod') hx.le])
  rw [boundary, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hm := mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hn1 hn2)) (Real.exp_pos (-x * Real.cosh v)).le
  simpa only [SpectralKernel.integrand] using (by convert! hm using 1; ring)

lemma tendsto_real_integrand_atTop (r : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (SpectralKernel.integrand r x) atTop (𝓝 0) := by
  have hsq : Tendsto (fun v : ℝ => x / 8 * v ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop (by positivity)
  have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).const_mul
    (Real.exp (2 * r ^ 2 / x)))
  simp only [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall (SpectralKernel.integrand_nonneg r x)) ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  simpa only [Function.comp_apply, neg_mul] using SpectralKernel.integrand_le_gaussian r hx hv

lemma tendsto_boundary_atTop (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (boundary ν x) atTop (𝓝 0) := by
  have h := ((tendsto_real_integrand_atTop |ν.re| hx).const_mul ‖ν‖).add
    ((tendsto_real_integrand_atTop (|ν.re| + 1) hx).const_mul x)
  simp only [mul_zero, add_zero] at h
  apply squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  exact norm_boundary_le ν hx hv

lemma integrable_equationIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (equationIntegrand ν x) (Ici 0) :=
  ((integrable_kIntegrand ν hx).const_mul (ν ^ 2)).sub
    ((((integrable_secondIntegrand ν hx).const_mul ((x : ℂ) ^ 2)).add
      ((integrable_firstIntegrand ν hx).const_mul (x : ℂ))).sub
      ((integrable_kIntegrand ν hx).const_mul ((x : ℂ) ^ 2)))

theorem K_bessel_equation (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ 2 * secondDerivative ν x + (x : ℂ) * firstDerivative ν x -
      ((x : ℂ) ^ 2 + ν ^ 2) * K ν x = 0 := by
  have h0 := integrable_kIntegrand ν hx
  have h1 := integrable_firstIntegrand ν hx
  have h2 := integrable_secondIntegrand ν hx
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun v _ => hasDerivAt_boundary ν x v)
    ((integrable_equationIntegrand ν hx).mono_set Ioi_subset_Ici_self)
    (tendsto_boundary_atTop ν hx)
  simp only [boundary, Real.cosh_zero, Complex.ofReal_zero, mul_zero, Complex.sinh_zero,
    Real.sinh_zero, zero_mul, add_zero, sub_zero] at h
  rw [← integral_Ici_eq_integral_Ioi] at h
  have hAdd : Integrable (fun v => (x : ℂ) ^ 2 * secondIntegrand ν x v +
      (x : ℂ) * firstIntegrand ν x v) (volume.restrict (Ici 0)) := by
    convert! (h2.const_mul ((x : ℂ) ^ 2)).add (h1.const_mul (x : ℂ)) using 1
  have hSub : Integrable (fun v => (x : ℂ) ^ 2 * secondIntegrand ν x v +
      (x : ℂ) * firstIntegrand ν x v - (x : ℂ) ^ 2 * kIntegrand ν x v)
      (volume.restrict (Ici 0)) := by
    convert! hAdd.sub (h0.const_mul ((x : ℂ) ^ 2)) using 1
  change (∫ v in Ici (0 : ℝ), ν ^ 2 * kIntegrand ν x v -
    ((x : ℂ) ^ 2 * secondIntegrand ν x v + (x : ℂ) * firstIntegrand ν x v -
      (x : ℂ) ^ 2 * kIntegrand ν x v)) = 0 at h
  rw [integral_sub (h0.const_mul (ν ^ 2)) hSub,
    integral_sub hAdd (h0.const_mul ((x : ℂ) ^ 2)),
    integral_add (h2.const_mul ((x : ℂ) ^ 2)) (h1.const_mul (x : ℂ)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h
  change ν ^ 2 * K ν x - ((x : ℂ) ^ 2 * secondDerivative ν x +
    (x : ℂ) * firstDerivative ν x - (x : ℂ) ^ 2 * K ν x) = 0 at h
  linear_combination -h

def logK (ν : ℂ) (u : ℝ) : ℂ := K ν (Real.exp u)
def logKDerivative (ν : ℂ) (u : ℝ) : ℂ := (Real.exp u : ℂ) * firstDerivative ν (Real.exp u)

theorem hasDerivAt_logK (ν : ℂ) (u : ℝ) :
    HasDerivAt (logK ν) (logKDerivative ν u) u := by
  convert! (hasDerivAt_K ν (Real.exp_pos u)).scomp u (Real.hasDerivAt_exp u) using 1

theorem hasDerivAt_logKDerivative (ν : ℂ) (u : ℝ) :
    HasDerivAt (logKDerivative ν) (((Real.exp u : ℂ) ^ 2 + ν ^ 2) * logK ν u) u := by
  have h := ((Real.hasDerivAt_exp u).ofReal_comp).mul
    ((hasDerivAt_firstDerivative ν (Real.exp_pos u)).scomp u (Real.hasDerivAt_exp u))
  change HasDerivAt (fun s : ℝ => (Real.exp s : ℂ) * firstDerivative ν (Real.exp s)) _ u
  convert! h using 1
  have hODE := K_bessel_equation ν (Real.exp_pos u)
  simp only [Complex.real_smul, Function.comp_apply] at *
  dsimp only [logK]
  linear_combination -hODE

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/Symmetry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

open BesselTransform

@[simp] theorem K_neg_order (ν : ℂ) (x : ℝ) : K (-ν) x = K ν x := by
  unfold K
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [kIntegrand, neg_mul, Complex.cosh_neg]

@[simp] theorem firstDerivative_neg_order (ν : ℂ) (x : ℝ) :
    firstDerivative (-ν) x = firstDerivative ν x := by
  unfold firstDerivative
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [firstIntegrand, kIntegrand, neg_mul, Complex.cosh_neg]

@[simp] theorem K_conj (ν : ℂ) (x : ℝ) : K (conj ν) x = conj (K ν x) := by
  rw [K, K, ← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [kIntegrand, map_mul, Complex.conj_ofReal, ← Complex.cosh_conj]

@[simp] theorem firstDerivative_conj (ν : ℂ) (x : ℝ) :
    firstDerivative (conj ν) x = conj (firstDerivative ν x) := by
  rw [firstDerivative, firstDerivative, ← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [firstIntegrand, kIntegrand, map_mul, map_neg, Complex.conj_ofReal,
    ← Complex.cosh_conj]

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/SpectralKernel/DifferentialEquation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def boundary (r x v : ℝ) : ℝ :=
  Real.exp (-x * Real.cosh v) *
    (r * Real.sinh (r * v) + x * Real.sinh v * Real.cosh (r * v))

def equationIntegrand (r x v : ℝ) : ℝ :=
  r ^ 2 * integrand r x v -
    (x ^ 2 * secondIntegrand r x v + x * firstIntegrand r x v - x ^ 2 * integrand r x v)

lemma hasDerivAt_boundary (r x v : ℝ) : HasDerivAt (boundary r x) (equationIntegrand r x v) v := by
  have hE := ((Real.hasDerivAt_cosh v).const_mul (-x)).exp
  have hS := (Real.hasDerivAt_sinh (r * v)).comp v ((hasDerivAt_id v).const_mul r)
  have hC := (Real.hasDerivAt_cosh (r * v)).comp v ((hasDerivAt_id v).const_mul r)
  have hB := (hS.const_mul r).add (((Real.hasDerivAt_sinh v).mul hC).const_mul x)
  convert! hE.mul hB using 1
  · funext s
    simp only [boundary, id_eq, Pi.mul_apply, Pi.add_apply, Function.comp_apply]
    congr 2 <;> ring
  · simp only [equationIntegrand, integrand, firstIntegrand, secondIntegrand, id_eq,
      mul_one, Pi.mul_apply, Pi.add_apply, Function.comp_apply]
    rw [Real.cosh_sq]
    ring

lemma boundary_abs_le {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 < x) (v : ℝ) :
    |boundary r x v| ≤ (r * Real.cosh v + x * Real.cosh v ^ 2) * Real.exp (-x * Real.cosh v) := by
  have hc : Real.cosh (r * v) ≤ Real.cosh v := by
    rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg hr]
    exact mul_le_of_le_one_left (abs_nonneg v) hr'
  have hS := (BesselTransform.abs_sinh_le_cosh (r * v)).trans hc
  have hV := BesselTransform.abs_sinh_le_cosh v
  have hs : |r * Real.sinh (r * v) + x * Real.sinh v * Real.cosh (r * v)| ≤
      r * Real.cosh v + x * Real.cosh v ^ 2 := by
    calc
      _ ≤ |r * Real.sinh (r * v)| + |x * Real.sinh v * Real.cosh (r * v)| := abs_add_le _ _
      _ = r * |Real.sinh (r * v)| + x * |Real.sinh v| * Real.cosh (r * v) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_pos hx,
          abs_of_pos (Real.cosh_pos _)]
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_left hS hr
        have h2 := mul_le_mul hV hc (Real.cosh_pos _).le (Real.cosh_pos _).le
        have h3 := mul_le_mul_of_nonneg_left h2 hx.le
        nlinarith only [h1, h3]
  rw [boundary, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

lemma tendsto_boundary_atTop {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 < x) :
    Tendsto (boundary r x) atTop (𝓝 0) := by
  have hu : Tendsto (fun v : ℝ => x * Real.cosh v) atTop atTop :=
    Tendsto.const_mul_atTop hx BesselTransform.tendsto_cosh_atTop_local
  have h1 : Tendsto (fun v : ℝ => Real.cosh v * Real.exp (-x * Real.cosh v)) atTop (𝓝 0) := by
    convert! ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu).const_mul x⁻¹ using 1
    · funext v
      simp only [Function.comp_apply, pow_one]
      field_simp
    · simp
  have h2 : Tendsto (fun v : ℝ => Real.cosh v ^ 2 * Real.exp (-x * Real.cosh v)) atTop (𝓝 0) := by
    convert! ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hu).const_mul (x⁻¹ ^ 2) using 1
    · funext v
      simp only [Function.comp_apply]
      field_simp
    · simp
  have hmajor : Tendsto (fun v : ℝ =>
      (r * Real.cosh v + x * Real.cosh v ^ 2) * Real.exp (-x * Real.cosh v)) atTop (𝓝 0) := by
    convert! (h1.const_mul r).add (h2.const_mul x) using 1
    · funext v
      ring
    · simp
  apply squeeze_zero_norm (fun v => ?_) hmajor
  simpa only [Real.norm_eq_abs] using boundary_abs_le hr hr' hx v

lemma integrable_equationIntegrand {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    IntegrableOn (equationIntegrand r x) (Ici 0) :=
  ((integrable_integrand r hx).const_mul (r ^ 2)).sub
    ((((integrable_secondIntegrand hr hx).const_mul (x ^ 2)).add
      ((integrable_firstIntegrand hr hx).const_mul x)).sub
      ((integrable_integrand r hx).const_mul (x ^ 2)))

theorem K_bessel_equation {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 < x) :
    x ^ 2 * secondDerivative r x + x * firstDerivative r x - (x ^ 2 + r ^ 2) * K r x = 0 := by
  have h0 := integrable_integrand r hx
  have h1 := integrable_firstIntegrand hr hx
  have h2 := integrable_secondIntegrand hr hx
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun v _ => hasDerivAt_boundary r x v)
    ((integrable_equationIntegrand hr hx).mono_set Ioi_subset_Ici_self)
    (tendsto_boundary_atTop hr hr' hx)
  simp only [boundary, Real.cosh_zero, mul_zero, Real.sinh_zero, mul_one, zero_mul,
    (add_zero), sub_zero] at h
  rw [← integral_Ici_eq_integral_Ioi] at h
  have hAdd : Integrable (fun v => x ^ 2 * secondIntegrand r x v + x * firstIntegrand r x v)
      (volume.restrict (Ici 0)) := by
    convert! (h2.const_mul (x ^ 2)).add (h1.const_mul x) using 1
  have hSub : Integrable (fun v =>
      x ^ 2 * secondIntegrand r x v + x * firstIntegrand r x v - x ^ 2 * integrand r x v)
      (volume.restrict (Ici 0)) := by
    convert! hAdd.sub (h0.const_mul (x ^ 2)) using 1
  change (∫ v in Ici (0 : ℝ), r ^ 2 * integrand r x v -
    (x ^ 2 * secondIntegrand r x v + x * firstIntegrand r x v - x ^ 2 * integrand r x v)) = 0 at h
  rw [integral_sub (h0.const_mul (r ^ 2)) hSub,
    integral_sub hAdd (h0.const_mul (x ^ 2)), integral_add (h2.const_mul (x ^ 2)) (h1.const_mul x),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h
  change r ^ 2 * K r x - (x ^ 2 * secondDerivative r x + x * firstDerivative r x - x ^ 2 * K r x) = 0 at h
  nlinarith

def logK (r u : ℝ) : ℝ := K r (Real.exp u)
def logKDerivative (r u : ℝ) : ℝ := Real.exp u * firstDerivative r (Real.exp u)

theorem hasDerivAt_logK {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    HasDerivAt (logK r) (logKDerivative r u) u := by
  convert! (hasDerivAt_K hr (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u) using 1
  dsimp [logKDerivative]
  ring

theorem hasDerivAt_logKDerivative {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (u : ℝ) :
    HasDerivAt (logKDerivative r) ((Real.exp u ^ 2 + r ^ 2) * logK r u) u := by
  have h := (Real.hasDerivAt_exp u).mul
    ((hasDerivAt_firstDerivative hr (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u))
  change HasDerivAt (fun s : ℝ => Real.exp s * firstDerivative r (Real.exp s)) _ u
  convert! h using 1
  have hODE := K_bessel_equation hr hr' (Real.exp_pos u)
  dsimp [logK]
  nlinarith

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralKernel/Decay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

theorem K_pos (r : ℝ) {x : ℝ} (hx : 0 < x) : 0 < K r x := by
  unfold K
  rw [integral_pos_iff_support_of_nonneg (fun v => integrand_nonneg r x v) (integrable_integrand r hx)]
  have hs : Function.support (integrand r x) = univ := by
    ext v
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).ne'
  rw [hs, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ici]
  exact ENNReal.zero_lt_top

theorem K_exponential_upper (r : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    K r x ≤ Real.exp (-x / 2) * K r (1 / 2) := by
  have hx0 : 0 < x := by linarith
  have hpoint (v : ℝ) : integrand r x v ≤ Real.exp (-x / 2) * integrand r (1 / 2) v := by
    have hc := Real.one_le_cosh v
    have hm := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hc)
    have ha : -x * Real.cosh v ≤ -x / 2 + -(1 / 2) * Real.cosh v := by nlinarith
    calc
      _ ≤ (Real.exp (-x / 2) * Real.exp (-(1 / 2) * Real.cosh v)) * Real.cosh (r * v) := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (Real.cosh_pos _).le
      _ = _ := by unfold integrand; ring
  have hi := integral_mono (integrable_integrand r hx0)
    ((integrable_integrand r (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.exp (-x / 2))) hpoint
  simpa only [integral_const_mul, K] using hi

theorem abs_firstDerivative_le {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    |firstDerivative r x| ≤ K (r + 1) x := by
  calc
    _ ≤ ∫ v in Ici (0 : ℝ), |firstIntegrand r x v| := by
      simpa only [Real.norm_eq_abs, firstDerivative] using norm_integral_le_integral_norm
        (f := firstIntegrand r x) (μ := volume.restrict (Ici (0 : ℝ)))
    _ ≤ K (r + 1) x := by
      apply integral_mono_ae (integrable_firstIntegrand hr hx).abs (integrable_integrand (r + 1) hx)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
      exact firstIntegrand_majorant hr le_rfl hv

theorem firstDerivative_exponential_upper {r x : ℝ} (hr : 0 ≤ r) (hx : 1 ≤ x) :
    |firstDerivative r x| ≤ Real.exp (-x / 2) * K (r + 1) (1 / 2) :=
  (abs_firstDerivative_le hr (by linarith)).trans (K_exponential_upper (r + 1) hx)

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralKernel/SquareTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/BesselTransform/KTestParts.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff

lemma contDiff_ofReal_infty : ContDiff ℝ ∞ (fun r : ℝ ↦ (r : ℂ)) :=
  Complex.ofRealCLM.contDiff

def kTestOperator (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  (Real.exp u : ℂ) ^ 2 * f u - deriv (deriv f) u

lemma kTestOperator_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (kTestOperator f) := by
  have h₁ := (contDiff_infty_iff_deriv.mp hf).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  exact (((contDiff_ofReal_infty.comp Real.contDiff_exp).pow 2 :
    ContDiff ℝ ∞ (fun u : ℝ ↦ (Real.exp u : ℂ) ^ 2)).mul hf).sub h₂

lemma kTestOperator_compact {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (kTestOperator f) :=
  hf.mul_left.sub hf.deriv.deriv

lemma tsupport_kTestOperator_subset (f : ℝ → ℂ) :
    tsupport (kTestOperator f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro u hu
  by_contra hnot
  have hf0 : f u = 0 := by by_contra he; exact hnot (subset_tsupport f he)
  have hd2 : deriv (deriv f) u = 0 :=
    deriv_of_notMem_tsupport (fun he ↦ hnot (tsupport_deriv_subset he))
  exact hu (by simp [kTestOperator, hf0, hd2])

lemma continuous_kLog (y : ℝ) : Continuous (kLog y) :=
  continuous_iff_continuousAt.mpr (fun u ↦ (hasDerivAt_kLog y u).continuousAt)

lemma continuous_kLogDeriv (y : ℝ) : Continuous (kLogDeriv y) :=
  continuous_iff_continuousAt.mpr (fun u ↦ (hasDerivAt_kLogDeriv y u).continuousAt)

lemma continuous_kLogSecond (y : ℝ) :
    Continuous (fun u : ℝ ↦ (Real.exp u ^ 2 - y ^ 2) * kLog y u) := by
  exact ((by fun_prop : Continuous (fun u : ℝ ↦ Real.exp u ^ 2 - y ^ 2))).mul (continuous_kLog y)

lemma integrable_mul_compact {F f : ℝ → ℂ} (hF : Continuous F)
    (hf : Continuous f) (hc : HasCompactSupport f) : Integrable (fun u ↦ F u * f u) :=
  (hF.mul hf).integrable_of_hasCompactSupport hc.mul_left

theorem kLog_two_parts {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (y : ℝ) :
    (∫ u : ℝ, (kLog y u : ℂ) * deriv (deriv f) u) =
      ∫ u : ℝ, (((Real.exp u ^ 2 - y ^ 2) * kLog y u : ℝ) : ℂ) * f u := by
  have hf₁ := (contDiff_infty_iff_deriv.mp hf).2
  have hf₂ := (contDiff_infty_iff_deriv.mp hf₁).2
  have hφ : Continuous (fun u : ℝ ↦ (kLog y u : ℂ)) := Complex.continuous_ofReal.comp (continuous_kLog y)
  have hφ₁ : Continuous (fun u : ℝ ↦ (kLogDeriv y u : ℂ)) := Complex.continuous_ofReal.comp (continuous_kLogDeriv y)
  have hφ₂ : Continuous (fun u : ℝ ↦ (((Real.exp u ^ 2 - y ^ 2) * kLog y u : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_kLogSecond y)
  have h₁ := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun u _ ↦ (hasDerivAt_kLog y u).ofReal_comp)
    (fun u _ ↦ (hf₁.differentiable (by simp) u).hasDerivAt)
    (integrable_mul_compact hφ hf₂.continuous hc.deriv.deriv)
    (integrable_mul_compact hφ₁ hf₁.continuous hc.deriv)
    (integrable_mul_compact hφ hf₁.continuous hc.deriv)
  have h₂ := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun u _ ↦ (hasDerivAt_kLogDeriv y u).ofReal_comp)
    (fun u _ ↦ (hf.differentiable (by simp) u).hasDerivAt)
    (integrable_mul_compact hφ₁ hf₁.continuous hc.deriv)
    (integrable_mul_compact hφ₂ hf.continuous hc)
    (integrable_mul_compact hφ₁ hf.continuous hc)
  change (∫ u : ℝ, (kLog y u : ℂ) * deriv (deriv f) u) =
    -(∫ u : ℝ, (kLogDeriv y u : ℂ) * deriv f u) at h₁
  change (∫ u : ℝ, (kLogDeriv y u : ℂ) * deriv f u) =
    -(∫ u : ℝ, (((Real.exp u ^ 2 - y ^ 2) * kLog y u : ℝ) : ℂ) * f u) at h₂
  rw [h₂, neg_neg] at h₁
  exact h₁

def kTestIntegral (y : ℝ) (f : ℝ → ℂ) : ℂ := ∫ u : ℝ, (kLog y u : ℂ) * f u

theorem kTestIntegral_operator {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (y : ℝ) :
    (y : ℂ) ^ 2 * kTestIntegral y f = kTestIntegral y (kTestOperator f) := by
  have hf₁ := (contDiff_infty_iff_deriv.mp hf).2
  have hf₂ := (contDiff_infty_iff_deriv.mp hf₁).2
  have hφ : Continuous (fun u : ℝ ↦ (kLog y u : ℂ)) := Complex.continuous_ofReal.comp (continuous_kLog y)
  have hφ₂ : Continuous (fun u : ℝ ↦ (((Real.exp u ^ 2 - y ^ 2) * kLog y u : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_kLogSecond y)
  have hE : Continuous (fun u : ℝ ↦ (Real.exp u : ℂ) ^ 2 * f u) := (by fun_prop : Continuous (fun u : ℝ ↦ (Real.exp u : ℂ) ^ 2)).mul hf.continuous
  have hEc : HasCompactSupport (fun u : ℝ ↦ (Real.exp u : ℂ) ^ 2 * f u) := hc.mul_left
  symm
  unfold kTestIntegral kTestOperator
  simp_rw [mul_sub]
  rw [integral_sub (integrable_mul_compact hφ hE hEc)
      (integrable_mul_compact hφ hf₂.continuous hc.deriv.deriv), kLog_two_parts hf hc y,
    ← integral_sub (integrable_mul_compact hφ hE hEc) (integrable_mul_compact hφ₂ hf.continuous hc)]
  calc
    _ = ∫ u : ℝ, (y : ℂ) ^ 2 * ((kLog y u : ℂ) * f u) := by
      congr 1
      funext u
      push_cast
      ring
    _ = _ := integral_const_mul _ _

theorem kTestIntegral_three_parts {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {y : ℝ} (hy : y ≠ 0) :
    kTestIntegral y f = (y : ℂ)⁻¹ ^ 6 *
      kTestIntegral y (kTestOperator (kTestOperator (kTestOperator f))) := by
  have h₀ := kTestIntegral_operator hf hc y
  have h₁ := kTestIntegral_operator (kTestOperator_smooth hf) (kTestOperator_compact hc) y
  have h₂ := kTestIntegral_operator (kTestOperator_smooth (kTestOperator_smooth hf))
    (kTestOperator_compact (kTestOperator_compact hc)) y
  have he : kTestIntegral y (kTestOperator (kTestOperator (kTestOperator f))) =
      (y : ℂ) ^ 6 * kTestIntegral y f := by
    rw [← h₂, ← h₁, ← h₀]
    ring
  rw [he]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  field_simp

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/KOperatorAlgebra.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open scoped Topology ContDiff

lemma smooth_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j f) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv j hf

def kMode (f : ℝ → ℂ) (k j : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (((2 * k : ℕ) : ℂ) * (u : ℂ)) * iteratedDeriv j f u

lemma kMode_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k j : ℕ) :
    ContDiff ℝ ∞ (kMode f k j) := by
  unfold kMode
  exact ((contDiff_const.mul contDiff_ofReal_infty).cexp :
    ContDiff ℝ ∞ (fun u : ℝ ↦ Complex.exp (((2 * k : ℕ) : ℂ) * (u : ℂ)))).mul
    (smooth_iteratedDeriv hf j)

lemma kMode_zero (f : ℝ → ℂ) (j : ℕ) : kMode f 0 j = iteratedDeriv j f := by
  funext u
  simp [kMode]

lemma hasDerivAt_kMode {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k j : ℕ) (u : ℝ) :
    HasDerivAt (kMode f k j)
      ((((2 * k : ℕ) : ℂ) * kMode f k j u) + kMode f k (j + 1) u) u := by
  have hF : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f u) u := by
    rw [iteratedDeriv_succ]
    exact ((smooth_iteratedDeriv hf j).differentiable (by simp) u).hasDerivAt
  change HasDerivAt (fun u : ℝ ↦ Complex.exp (((2 * k : ℕ) : ℂ) * (u : ℂ)) * iteratedDeriv j f u) _ u
  convert! (hasDerivAt_exp_linear ((2 * k : ℕ) : ℂ) u).mul hF using 1
  dsimp [kMode]
  ring

lemma hasDerivAt_deriv_kMode {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k j : ℕ) (u : ℝ) :
    HasDerivAt (deriv (kMode f k j))
      (4 * (k : ℂ) ^ 2 * kMode f k j u +
        4 * (k : ℂ) * kMode f k (j + 1) u + kMode f k (j + 2) u) u := by
  have hD : deriv (kMode f k j) = fun s ↦ ((2 * k : ℕ) : ℂ) * kMode f k j s + kMode f k (j + 1) s :=
    funext (fun s ↦ (hasDerivAt_kMode hf k j s).deriv)
  rw [hD]
  have hd := ((hasDerivAt_kMode hf k j u).const_mul ((2 * k : ℕ) : ℂ)).add
    (hasDerivAt_kMode hf k (j + 1) u)
  convert! hd using 1
  push_cast
  norm_num only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 by norm_num]
  ring

lemma argument_mul_kMode (f : ℝ → ℂ) (k j : ℕ) (u : ℝ) :
    (Real.exp u : ℂ) ^ 2 * kMode f k j u = kMode f (k + 1) j u := by
  simp only [kMode]
  rw [Complex.ofReal_exp, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

lemma kTestOperator_mode {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k j : ℕ) :
    kTestOperator (kMode f k j) = fun u ↦
      kMode f (k + 1) j u - kMode f k (j + 2) u -
        (4 * (k : ℂ)) * kMode f k (j + 1) u - (4 * (k : ℂ) ^ 2) * kMode f k j u := by
  funext u
  rw [kTestOperator, (hasDerivAt_deriv_kMode hf k j u).deriv, argument_mul_kMode]
  ring

lemma kTestOperator_sub {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    kTestOperator (fun u ↦ f u - g u) = fun u ↦ kTestOperator f u - kTestOperator g u := by
  have hf₁ := (contDiff_infty_iff_deriv.mp hf).2
  have hg₁ := (contDiff_infty_iff_deriv.mp hg).2
  have hD₁ : deriv (fun u ↦ f u - g u) = fun u ↦ deriv f u - deriv g u :=
    funext (fun u ↦ (((hf.differentiable (by simp) u).hasDerivAt).sub
      ((hg.differentiable (by simp) u).hasDerivAt)).deriv)
  funext u
  have hD₂ : deriv (fun u ↦ deriv f u - deriv g u) u = deriv (deriv f) u - deriv (deriv g) u :=
    (((hf₁.differentiable (by simp) u).hasDerivAt).sub
      ((hg₁.differentiable (by simp) u).hasDerivAt)).deriv
  simp only [kTestOperator]
  rw [hD₁, hD₂]
  ring

lemma kTestOperator_const_mul (c : ℂ) (f : ℝ → ℂ) :
    kTestOperator (fun u ↦ c * f u) = fun u ↦ c * kTestOperator f u := by
  funext u
  simp only [kTestOperator, deriv_const_mul_field']
  ring

lemma kTestOperator_zero : kTestOperator (fun _ : ℝ ↦ (0 : ℂ)) = 0 := by
  funext u
  simp [kTestOperator]

theorem kTestOperator_cube {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    kTestOperator (kTestOperator (kTestOperator f)) = fun u ↦
      kMode f 3 0 u - 3 * kMode f 2 2 u - 12 * kMode f 2 1 u - 20 * kMode f 2 0 u +
        3 * kMode f 1 4 u + 12 * kMode f 1 3 u + 28 * kMode f 1 2 u +
          32 * kMode f 1 1 u + 16 * kMode f 1 0 u - kMode f 0 6 u := by
  have hf0 : kMode f 0 0 = f := by rw [kMode_zero]; simp
  have hk : ∀ k j : ℕ, ContDiff ℝ ∞ (kMode f k j) := kMode_smooth hf
  calc
    _ = kTestOperator (kTestOperator (kTestOperator (kMode f 0 0))) := by rw [hf0]
    _ = _ := by
      simp (disch := fun_prop) only [kTestOperator_mode, kTestOperator_sub, kTestOperator_const_mul,
        kTestOperator_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, mul_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, one_mul, Nat.reduceAdd]
      funext u
      ring

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/SpectralGap/Hecke/CoefficientScaling.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Hecke

noncomputable section

end

end Erdos287.SpectralGap.Hecke
end

-- Source: Erdos287/TauCetiPort/Smooth/KernelEnvelope.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

def fourierKernelIntegrand (ρ : ℤ → ℂ) (r : ℝ) (p : ℤ × ℝ) (z : ℂ) : ℂ :=
  (ρ p.1 * (Real.cosh (r * p.2) : ℂ)) • Complex.exp (decayPhase p.1 p.2 z)

lemma fourierKernelIntegrand_contDiff (ρ : ℤ → ℂ) (r : ℝ) (p : ℤ × ℝ) :
    ContDiff ℝ ∞ (fourierKernelIntegrand ρ r p) := by
  exact ((Complex.contDiff_exp (𝕜 := ℝ)).comp (decayPhase p.1 p.2).contDiff).const_smul _

lemma cosh_pow_mul_cosh_le (r : ℝ) {v : ℝ} (hv : 0 ≤ v) (k : ℕ) :
    Real.cosh v ^ k * Real.cosh (r * v) ≤ Real.cosh ((|r| + (k : ℝ)) * v) := by
  have he : Real.cosh (r * v) = Real.cosh (|r| * v) := by
    rw [← Real.cosh_abs (r * v), abs_mul, abs_of_nonneg hv]
  induction k with
  | zero => simp [he]
  | succ k ih =>
    calc
      _ = Real.cosh v * (Real.cosh v ^ k * Real.cosh (r * v)) := by rw [pow_succ]; ring
      _ ≤ Real.cosh v * Real.cosh ((|r| + (k : ℝ)) * v) :=
        mul_le_mul_of_nonneg_left ih (Real.cosh_pos _).le
      _ ≤ Real.cosh (v + (|r| + (k : ℝ)) * v) :=
        SpectralKernel.cosh_mul_le_cosh_add hv (by positivity)
      _ = _ := by congr 1; push_cast; ring

def kernelJetEnvelope (C r b : ℝ) (k : ℕ) (p : ℤ × ℝ) : ℝ :=
  (C * (4 * Real.pi) ^ k) *
    ((1 + (p.1.natAbs : ℝ)) ^ (k + 1) * Real.exp (-(Real.pi * b) * (p.1.natAbs : ℝ))) *
      SpectralKernel.integrand (|r| + (k : ℝ)) (Real.pi * b) p.2

lemma kernelJetEnvelope_integrable (C r : ℝ) {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (kernelJetEnvelope C r b k)
      ((Measure.count : Measure ℤ).prod (volume.restrict (Ici (0 : ℝ)))) := by
  have hn : Integrable (fun n : ℤ => (1 + (n.natAbs : ℝ)) ^ (k + 1) *
      Real.exp (-(Real.pi * b) * (n.natAbs : ℝ))) Measure.count := by
    rw [integrable_count_iff]
    apply (summable_frequencyEnvelope (k + 1) (mul_pos Real.pi_pos hb)).congr
    intro n
    exact (Real.norm_of_nonneg (by positivity)).symm

  exact (hn.const_mul (C * (4 * Real.pi) ^ k)).mul_prod
    (SpectralKernel.integrable_integrand _ (mul_pos Real.pi_pos hb))

set_option maxHeartbeats 600000 in

theorem fourierKernelIntegrand_jet_le {ρ : ℤ → ℂ} {C r b : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ n, ‖ρ n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hρ0 : ρ 0 = 0)
    (hb : 0 < b) (k : ℕ) {p : ℤ × ℝ} (hv : 0 ≤ p.2) {z : ℂ} (hz : b ≤ z.im) :
    ‖iteratedFDeriv ℝ k (fourierKernelIntegrand ρ r p) z‖ ≤ kernelJetEnvelope C r b k p := by
  obtain ⟨n, v⟩ := p
  dsimp only at hv
  have hexp : ContDiff ℝ ∞ (fun z => Complex.exp (decayPhase n v z)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (decayPhase n v).contDiff
  change ‖iteratedFDeriv ℝ k
    (fun z : ℂ => (ρ n * (Real.cosh (r * v) : ℂ)) • Complex.exp (decayPhase n v z)) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply'
    ((hexp.of_le (by exact_mod_cast le_top)).contDiffAt), norm_smul]
  by_cases hn : n = 0
  · subst n
    simp only [hρ0, zero_mul, norm_zero, zero_mul]
    unfold kernelJetEnvelope SpectralKernel.integrand
    positivity
  have hm : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) ≤ n.natAbs := Nat.cast_nonneg _
  have hc := Real.one_le_cosh v
  have hsplit : -(2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im) ≤
      -(Real.pi * b) * (n.natAbs : ℝ) + -(Real.pi * b) * Real.cosh v := by
    have h1 := mul_le_mul_of_nonneg_left hc hm0
    have h2 := mul_le_mul_of_nonneg_right hm (Real.cosh_pos v).le
    have h3 := mul_le_mul_of_nonneg_left hz
      (by positivity : 0 ≤ 2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v)
    nlinarith [mul_nonneg (mul_pos Real.pi_pos hb).le (by linarith :
      0 ≤ 2 * (n.natAbs : ℝ) * Real.cosh v - (n.natAbs : ℝ) - Real.cosh v)]
  have he : Real.exp (-(2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im)) ≤
      Real.exp (-(Real.pi * b) * (n.natAbs : ℝ)) * Real.exp (-(Real.pi * b) * Real.cosh v) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hsplit
  have hd := (norm_iteratedFDeriv_cexp_comp_le (decayPhase n v) k z).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (decayPhase_norm_le n v) k)
      (norm_nonneg _))
  rw [norm_exp_decayPhase] at hd
  have hnorm : ‖ρ n * (Real.cosh (r * v) : ℂ)‖ = ‖ρ n‖ * Real.cosh (r * v) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  rw [hnorm]
  have hpow := pow_le_pow_left₀ hm0 (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) k
  have hcosh := cosh_pow_mul_cosh_le r hv k
  have hh := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ‖ρ n‖ * Real.cosh (r * v))
  calc
    _ ≤ (‖ρ n‖ * Real.cosh (r * v)) *
        (Real.exp (-(2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im)) *
          (4 * Real.pi * (n.natAbs : ℝ) * Real.cosh v) ^ k) := hh
    _ ≤ (C * (1 + (n.natAbs : ℝ)) * Real.cosh (r * v)) *
        ((Real.exp (-(Real.pi * b) * (n.natAbs : ℝ)) *
          Real.exp (-(Real.pi * b) * Real.cosh v)) *
            (4 * Real.pi * (n.natAbs : ℝ) * Real.cosh v) ^ k) := by
      gcongr
      · exact hρ n
    _ = (C * (4 * Real.pi) ^ k) *
        ((1 + (n.natAbs : ℝ)) * (n.natAbs : ℝ) ^ k *
          Real.exp (-(Real.pi * b) * (n.natAbs : ℝ))) *
            (Real.exp (-(Real.pi * b) * Real.cosh v) *
              (Real.cosh v ^ k * Real.cosh (r * v))) := by rw [mul_pow, mul_pow]; ring
    _ ≤ (C * (4 * Real.pi) ^ k) *
        ((1 + (n.natAbs : ℝ)) * (1 + (n.natAbs : ℝ)) ^ k *
          Real.exp (-(Real.pi * b) * (n.natAbs : ℝ))) *
            (Real.exp (-(Real.pi * b) * Real.cosh v) *
              Real.cosh ((|r| + (k : ℝ)) * v)) := by gcongr
    _ = _ := by unfold kernelJetEnvelope SpectralKernel.integrand; rw [pow_succ]; ring

end

end Erdos287.TauCetiPort.Smooth
end

