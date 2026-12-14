import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack02
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack13
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack19
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack23

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 24 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/KHeatShift.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def kShiftHeat (x θ u : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ) * Complex.cosh ((u : ℂ) + (θ : ℂ) * Complex.I))

def kShiftFirstU (x θ u : ℝ) : ℂ :=
  -(x : ℂ) * Complex.sinh ((u : ℂ) + (θ : ℂ) * Complex.I) * kShiftHeat x θ u

def kShiftPhase (t u : ℝ) : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))

def kShiftFourierKernel (x θ t u : ℝ) : ℂ := kShiftHeat x θ u * kShiftPhase t u

def kShiftFourierFirst (x θ t u : ℝ) : ℂ :=
  (Complex.I * kShiftFirstU x θ u) * kShiftPhase t u

def kShiftFourier (x θ t : ℝ) : ℂ := ∫ u : ℝ, kShiftFourierKernel x θ t u

lemma cosh_shift_explicit (u θ : ℝ) :
    Complex.cosh ((u : ℂ) + (θ : ℂ) * Complex.I) =
      ((Real.cosh u * Real.cos θ : ℝ) : ℂ) +
        ((Real.sinh u * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

lemma norm_sinh_le_real_cosh (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.cosh z.re := by
  rw [Complex.sinh, Real.cosh_eq, norm_div]
  norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h := norm_sub_le (Complex.exp z) (Complex.exp (-z))
  simpa only [Complex.norm_exp, Complex.neg_re] using h

lemma norm_kShiftHeat (x θ u : ℝ) :
    ‖kShiftHeat x θ u‖ = Real.exp (-(x * Real.cos θ) * Real.cosh u) := by
  rw [kShiftHeat, Complex.norm_exp, cosh_shift_explicit]
  simp only [Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    (add_zero), Complex.neg_im]
  congr 1
  ring

lemma norm_kShiftPhase (t u : ℝ) : ‖kShiftPhase t u‖ = 1 := by
  simp [kShiftPhase, Complex.norm_exp]

set_option maxHeartbeats 1000000 in
lemma hasDerivAt_kShiftHeat_u (x θ u : ℝ) :
    HasDerivAt (kShiftHeat x θ) (kShiftFirstU x θ u) u := by
  have hArg : HasDerivAt (fun u : ℝ => (u : ℂ) + (θ : ℂ) * Complex.I) 1 u :=
    Complex.ofRealCLM.hasDerivAt.add_const _
  convert! (((Complex.hasDerivAt_cosh ((u : ℂ) + (θ : ℂ) * Complex.I)).comp u hArg).const_mul
    (-(x : ℂ))).cexp using 1
  simp only [kShiftFirstU, kShiftHeat, Function.comp_apply, mul_one]
  ring

set_option maxHeartbeats 1000000 in
lemma hasDerivAt_kShiftHeat_theta (x θ u : ℝ) :
    HasDerivAt (fun θ => kShiftHeat x θ u) (Complex.I * kShiftFirstU x θ u) θ := by
  have hArg : HasDerivAt (fun θ : ℝ => (u : ℂ) + (θ : ℂ) * Complex.I) Complex.I θ := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (u : ℂ)
  convert! (((Complex.hasDerivAt_cosh ((u : ℂ) + (θ : ℂ) * Complex.I)).comp θ hArg).const_mul
    (-(x : ℂ))).cexp using 1
  simp only [kShiftFirstU, kShiftHeat, Function.comp_apply]
  ring

lemma hasDerivAt_kShiftPhase (t u : ℝ) :
    HasDerivAt (kShiftPhase t) ((-Complex.I * (t : ℂ)) * kShiftPhase t u) u := by
  convert! (Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I * (t : ℂ))).cexp using 1
  simp only [kShiftPhase, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
  ring

lemma hasDerivAt_kShiftFourierKernel_u (x θ t u : ℝ) :
    HasDerivAt (kShiftFourierKernel x θ t)
      (kShiftFirstU x θ u * kShiftPhase t u -
        (Complex.I * (t : ℂ)) * kShiftFourierKernel x θ t u) u := by
  convert! (hasDerivAt_kShiftHeat_u x θ u).mul (hasDerivAt_kShiftPhase t u) using 1
  dsimp only [kShiftFourierKernel]
  ring

lemma hasDerivAt_kShiftFourierKernel_theta (x θ t u : ℝ) :
    HasDerivAt (fun θ => kShiftFourierKernel x θ t u) (kShiftFourierFirst x θ t u) θ :=
  (hasDerivAt_kShiftHeat_theta x θ u).mul_const _

theorem kShiftFourier_uniform_bounds {x c θ : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hθ : c ≤ Real.cos θ) (t u : ℝ) :
    ‖kShiftFourierKernel x θ t u‖ ≤ watsonEnvelope (2 * x * c) u ∧
    ‖kShiftFirstU x θ u * kShiftPhase t u‖ ≤ x * watsonEnvelope (2 * x * c) u ∧
    ‖kShiftFourierFirst x θ t u‖ ≤ x * watsonEnvelope (2 * x * c) u := by
  have he : Real.exp (-(x * Real.cos θ) * Real.cosh u) ≤
      Real.exp (-(x * c) * Real.cosh u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hθ hx.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ hx.le) (Real.cosh_pos u).le]
  have hcosh : Real.cosh u ≤ Real.cosh u ^ 2 := by nlinarith [Real.one_le_cosh u]
  have henvelope : watsonEnvelope (2 * x * c) u =
      Real.cosh u ^ 2 * Real.exp (-(x * c) * Real.cosh u) := by unfold watsonEnvelope; congr 2; ring
  have hsinh : ‖Complex.sinh ((u : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ Real.cosh u := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using
      norm_sinh_le_real_cosh ((u : ℂ) + (θ : ℂ) * Complex.I)
  have hfirst : ‖kShiftFirstU x θ u * kShiftPhase t u‖ ≤
      x * watsonEnvelope (2 * x * c) u := by
    rw [norm_mul, norm_kShiftPhase, mul_one, kShiftFirstU, norm_mul, norm_mul,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, norm_kShiftHeat, henvelope]
    calc
      _ ≤ (x * (Real.cosh u ^ 2)) * Real.exp (-(x * c) * Real.cosh u) := by
        gcongr
        exact hsinh.trans hcosh
      _ = _ := by ring
  refine ⟨?_, hfirst, ?_⟩
  · rw [kShiftFourierKernel, norm_mul, norm_kShiftPhase, mul_one, norm_kShiftHeat, henvelope]
    exact he.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [Real.one_le_cosh u]))
  · simpa only [kShiftFourierFirst, norm_mul, Complex.norm_I, one_mul] using hfirst

theorem kShiftFourier_integrable {x θ : ℝ} (hx : 0 < x) (hθ : 0 < Real.cos θ) (t : ℝ) :
    Integrable (kShiftFourierKernel x θ t) ∧
      Integrable (fun u => kShiftFirstU x θ u * kShiftPhase t u) ∧
      Integrable (kShiftFourierFirst x θ t) := by
  have hi := integrable_watsonEnvelope (show 0 < 2 * x * Real.cos θ by positivity)
  refine ⟨hi.mono' (by unfold kShiftFourierKernel kShiftHeat kShiftPhase; fun_prop)
    (Eventually.of_forall (fun u => (kShiftFourier_uniform_bounds hx hθ le_rfl t u).1)),
    (hi.const_mul x).mono' (by unfold kShiftFirstU kShiftHeat kShiftPhase; fun_prop)
      (Eventually.of_forall (fun u => (kShiftFourier_uniform_bounds hx hθ le_rfl t u).2.1)),
    (hi.const_mul x).mono' (by unfold kShiftFourierFirst kShiftFirstU kShiftHeat kShiftPhase; fun_prop)
      (Eventually.of_forall (fun u => (kShiftFourier_uniform_bounds hx hθ le_rfl t u).2.2))⟩

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KOrderShift.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

lemma kShiftFourierKernel_tendsto_zero {x θ : ℝ} (hx : 0 < x)
    (hθ : 0 < Real.cos θ) (t : ℝ) :
    Tendsto (kShiftFourierKernel x θ t) atBot (𝓝 0) ∧
      Tendsto (kShiftFourierKernel x θ t) atTop (𝓝 0) := by
  have hp : 0 < x * Real.cos θ := mul_pos hx hθ
  have hcoshbot : Tendsto Real.cosh atBot atTop := by
    simpa only [Function.comp_def, Real.cosh_neg] using
      BesselTransform.tendsto_cosh_atTop_local.comp tendsto_neg_atBot_atTop
  have htop := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hp BesselTransform.tendsto_cosh_atTop_local)
  have hbot := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hp hcoshbot)
  simp only [Function.comp_def, neg_mul] at htop hbot
  have hn (u : ℝ) : ‖kShiftFourierKernel x θ t u‖ =
      Real.exp (-(x * Real.cos θ) * Real.cosh u) := by
    rw [kShiftFourierKernel, norm_mul, norm_kShiftPhase, mul_one, norm_kShiftHeat]
  simp only [neg_mul] at hn
  exact ⟨squeeze_zero_norm' (Eventually.of_forall (fun u => (hn u).le)) hbot,
    squeeze_zero_norm' (Eventually.of_forall (fun u => (hn u).le)) htop⟩

lemma kShift_integral_first_u {x θ : ℝ} (hx : 0 < x) (hθ : 0 < Real.cos θ) (t : ℝ) :
    (∫ u : ℝ, kShiftFirstU x θ u * kShiftPhase t u) =
      (Complex.I * (t : ℂ)) * kShiftFourier x θ t := by
  obtain ⟨h0, h1, _⟩ := kShiftFourier_integrable hx hθ t
  obtain ⟨hbot, htop⟩ := kShiftFourierKernel_tendsto_zero hx hθ t
  have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_kShiftFourierKernel_u x θ t)
    (h1.sub (h0.const_mul (Complex.I * (t : ℂ)))) hbot htop
  rw [integral_sub h1 (h0.const_mul _), integral_const_mul, sub_self] at h
  exact sub_eq_zero.mp h

theorem hasDerivAt_kShiftFourier_theta {x θ : ℝ} (hx : 0 < x)
    (hθ : 0 < Real.cos θ) (t : ℝ) :
    HasDerivAt (fun θ => kShiftFourier x θ t) (-(t : ℂ) * kShiftFourier x θ t) θ := by
  let c := Real.cos θ / 2
  have hc : 0 < c := half_pos hθ
  let S := {s : ℝ | c ≤ Real.cos s}
  have hS : S ∈ 𝓝 θ := by
    have h := Real.continuous_cos.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show c < Real.cos θ by dsimp [c]; linarith))
    filter_upwards [h] with s hs
    exact (show c < Real.cos s from hs).le
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s u => kShiftFourierKernel x s t u)
    (F' := fun s u => kShiftFourierFirst x s t u) hS
    (Eventually.of_forall (fun _ => by unfold kShiftFourierKernel kShiftHeat kShiftPhase; fun_prop))
    (kShiftFourier_integrable hx hθ t).1
    (by unfold kShiftFourierFirst kShiftFirstU kShiftHeat kShiftPhase; fun_prop)
    (Eventually.of_forall (fun u s hs => (kShiftFourier_uniform_bounds hx hc hs t u).2.2))
    ((integrable_watsonEnvelope (show 0 < 2 * x * c by positivity)).const_mul x)
    (Eventually.of_forall (fun u s _ => hasDerivAt_kShiftFourierKernel_theta x s t u))).2
  apply hd.congr_deriv
  change (∫ u : ℝ, (Complex.I * kShiftFirstU x θ u) * kShiftPhase t u) = _
  simp_rw [mul_assoc]
  rw [integral_const_mul, kShift_integral_first_u hx hθ t]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma kShiftFourier_zero {x : ℝ} (hx : 0 < x) (t : ℝ) :
    kShiftFourier x 0 t = 2 * BesselTransform.K ((t : ℂ) * Complex.I) x := by
  have heq : kShiftFourierKernel x 0 t =
      BesselConnection.wholeIntegrand (-((t : ℂ) * Complex.I)) x := by
    ext u
    simp only [kShiftFourierKernel, kShiftHeat, kShiftPhase, Complex.ofReal_zero,
      zero_mul, add_zero, ← Complex.ofReal_cosh, BesselConnection.wholeIntegrand]
    have he : Complex.exp (-(x : ℂ) * (Real.cosh u : ℂ)) =
        (Real.exp (-x * Real.cosh u) : ℂ) := by push_cast; rfl
    rw [he]
    congr 1
    congr 1
    ring
  rw [kShiftFourier, heq, BesselConnection.integral_wholeIntegrand _ hx,
    BesselTransform.K_neg_order]

theorem kShiftFourier_eq_exp_K {x θ : ℝ} (hx : 0 < x)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (t : ℝ) :
    kShiftFourier x θ t = (Real.exp (-t * θ) : ℂ) *
      (2 * BesselTransform.K ((t : ℂ) * Complex.I) x) := by
  let F : ℝ → ℂ := fun s => (Real.exp (t * s) : ℂ) * kShiftFourier x s t
  have hderiv (s : ℝ) (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
      HasDerivAt F 0 s := by
    have h := (((hasDerivAt_id s).const_mul t).exp.ofReal_comp).mul
      (hasDerivAt_kShiftFourier_theta hx (Real.cos_pos_of_mem_Ioo hs) t)
    convert! h using 1
    simp only [Complex.ofReal_mul, Complex.ofReal_one, mul_one]
    ring
  obtain ⟨a, ha⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hderiv s hs).deriv)
  have hzero : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have heq : (Real.exp (t * θ) : ℂ) * kShiftFourier x θ t =
      2 * BesselTransform.K ((t : ℂ) * Complex.I) x := by
    have h := (ha θ hθ).trans (ha 0 hzero).symm
    simpa only [F, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
      kShiftFourier_zero hx] using h
  have he : (Real.exp (t * θ) : ℂ) * (Real.exp (-t * θ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show t * θ + -t * θ = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos (t * θ)).ne')
  rw [heq, ← mul_assoc, he, one_mul]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KShiftIntegrability.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

lemma integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|)) := by
  have hp : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun _ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_pos (show 0 < t from ht)]
  have hn : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Iic 0) := by
    convert! hp.comp_neg using 1
    · ext t
      simp only [abs_neg]
    · ext t
      simp
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hn, hp⟩

def weightedImaginaryK (x θ t : ℝ) : ℂ :=
  (Real.exp (-θ * t) : ℂ) * BesselTransform.K ((t : ℂ) * Complex.I) x

theorem norm_weightedImaginaryK_le {x θ δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ)
    (hδpi : δ < Real.pi / 2) (hθδ : |θ| < δ) (t : ℝ) :
    ‖weightedImaginaryK x θ t‖ ≤ SpectralKernel.K 0 (x * Real.cos δ) *
      Real.exp (-(δ - |θ|) * |t|) := by
  have hk := BesselTransform.norm_K_imag_le_shift hx (abs_nonneg t) hδ hδpi
  rw [BesselTransform.K_imag_abs_order] at hk
  have hp : 0 ≤ SpectralKernel.K 0 (x * Real.cos δ) := BesselTransform.realK_nonneg _ _
  have hθt : -θ * t ≤ |θ| * |t| := by
    have h := neg_le_abs (θ * t)
    simpa only [abs_mul, neg_mul] using h
  rw [weightedImaginaryK, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-θ * t) * (Real.exp (-|t| * δ) * SpectralKernel.K 0 (x * Real.cos δ)) :=
      mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
    _ = SpectralKernel.K 0 (x * Real.cos δ) * Real.exp (-θ * t - |t| * δ) := by
      rw [show -θ * t - |t| * δ = -θ * t + -|t| * δ by ring, Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hp
      apply Real.exp_le_exp.mpr
      nlinarith

theorem weightedImaginaryK_integrable {x θ : ℝ} (hx : 0 < x)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : Integrable (weightedImaginaryK x θ) := by
  let δ := (|θ| + Real.pi / 2) / 2
  have hθabs : |θ| < Real.pi / 2 := abs_lt.mpr hθ
  have hθδ : |θ| < δ := by dsimp [δ]; linarith
  have hδ : 0 ≤ δ := (abs_nonneg θ).trans hθδ.le
  have hδpi : δ < Real.pi / 2 := by dsimp [δ]; linarith
  have horder := (BesselConnection.differentiable_K_order hx).continuous
  apply ((integrable_exp_neg_abs (sub_pos.mpr hθδ)).const_mul
    (SpectralKernel.K 0 (x * Real.cos δ))).mono'
    (by unfold weightedImaginaryK; fun_prop)
  exact Eventually.of_forall (norm_weightedImaginaryK_le hx hδ hδpi hθδ)

theorem kShiftHeat_integrable {x θ : ℝ} (hx : 0 < x)
    (hθ : 0 < Real.cos θ) : Integrable (kShiftHeat x θ) := by
  have h := (kShiftFourier_integrable hx hθ 0).1
  change Integrable (fun u => kShiftFourierKernel x θ 0 u) at h
  simpa only [kShiftFourierKernel, kShiftPhase, Complex.ofReal_zero, mul_zero,
    zero_mul, Complex.exp_zero, mul_one] using h

lemma kShiftHeat_fourier (x θ w : ℝ) :
    𝓕 (kShiftHeat x θ) w = kShiftFourier x θ (2 * Real.pi * w) := by
  rw [Real.fourier_eq', kShiftFourier]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  simp only [kShiftFourierKernel, kShiftPhase, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have he : (((-2 * Real.pi * (w * u) : ℝ) : ℂ) * Complex.I) =
      -Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (u : ℂ) := by push_cast; ring
  rw [he]
  exact mul_comm _ _

theorem kShiftHeat_fourier_integrable {x θ : ℝ} (hx : 0 < x)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : Integrable (𝓕 (kShiftHeat x θ)) := by
  have hi := ((weightedImaginaryK_integrable hx hθ).comp_mul_left'
    (show (2 * Real.pi : ℝ) ≠ 0 by positivity)).const_mul (2 : ℂ)
  apply hi.congr
  apply Eventually.of_forall
  intro w
  rw [kShiftHeat_fourier, kShiftFourier_eq_exp_K hx hθ]
  dsimp only [weightedImaginaryK]
  have he : -θ * (2 * Real.pi * w) = -(2 * Real.pi * w) * θ := by ring
  rw [he]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/WatsonIntegrals.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

private lemma pkb494f4_abs_sinh_le_cosh (u : ℝ) : |Real.sinh u| ≤ Real.cosh u := by
  have hc := Real.cosh_pos u
  have hs := Real.cosh_sq_sub_sinh_sq u
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Real.cosh u + Real.sinh u),
    sq_nonneg (Real.cosh u - Real.sinh u)]

theorem watson_kernels_uniform_bound (ν : ℂ) {b c M t : ℝ} (hb : 0 < b)
    (hc : 0 < c) (hM : 1 ≤ M) (hct : c ≤ watsonC b t)
    (hC : watsonC b t ≤ M) (hA : watsonA b t ≤ M) (u : ℝ) :
    ‖watsonKernel ν b t u‖ ≤
        (10 * M ^ 2 * watsonBoundConstant (2 * ν) c) * watsonEnvelope c u ∧
    ‖watsonFirstKernel ν b t u‖ ≤
        (10 * M ^ 2 * watsonBoundConstant (2 * ν) c) * watsonEnvelope c u ∧
    ‖watsonSecondKernel ν b t u‖ ≤
        (10 * M ^ 2 * watsonBoundConstant (2 * ν) c) * watsonEnvelope c u := by
  let X := Real.cosh u
  let A := watsonA b t
  let W := watsonArgument b t u
  let B := watsonBoundConstant (2 * ν) c * Real.exp (-(c / 2) * Real.cosh u)
  have hX : 1 ≤ X := Real.one_le_cosh u
  have hA0 : 0 ≤ A := by unfold A watsonA; positivity
  have hW0 : 0 ≤ W := by unfold W watsonArgument watsonC; positivity
  have hW : W ≤ M * X := mul_le_mul_of_nonneg_right hC (Real.cosh_pos u).le
  have hB : 0 ≤ B := mul_nonneg (watsonBoundConstant_pos _ hc).le (Real.exp_pos _).le
  obtain ⟨h0, h1, h2⟩ := nAtiveK_cosh_uniform_bounds (2 * ν) hc hct u
  change ‖BesselTransform.K (2 * ν) W‖ ≤ B at h0
  change ‖BesselConnection.firstDerivative (2 * ν) W‖ ≤ B at h1
  change ‖BesselConnection.secondDerivative (2 * ν) W‖ ≤ B at h2
  have hS := pkb494f4_abs_sinh_le_cosh u
  have hMX : 1 ≤ M * X := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hX)]
  have hXsq : X ≤ X ^ 2 := by nlinarith
  have hsmall : 0 ≤ 10 * M ^ 2 * X ^ 2 - 1 := by nlinarith [sq_nonneg (M * X)]
  have hfirst : ‖watsonFirstKernel ν b t u‖ ≤ 2 * M * X * B := by
    unfold watsonFirstKernel
    rw [norm_mul, norm_watsonPhase, one_mul]
    calc
      _ ≤ ‖(W : ℂ) / 2 * BesselConnection.firstDerivative (2 * ν) W‖ +
          ‖Complex.I * (A : ℂ) * (Real.sinh u : ℂ) * BesselTransform.K (2 * ν) W‖ :=
        norm_add_le _ _
      _ = W / 2 * ‖BesselConnection.firstDerivative (2 * ν) W‖ +
          A * |Real.sinh u| * ‖BesselTransform.K (2 * ν) W‖ := by
        simp only [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hW0, abs_of_nonneg hA0, one_mul]
        norm_num
      _ ≤ (M * X) * B + (M * X) * B := by
        apply add_le_add
        · exact mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
        · exact mul_le_mul (mul_le_mul hA hS (abs_nonneg _) (by positivity)) h0
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hcoeff1 : W / 4 + A * W * |Real.sinh u| ≤ 2 * (M * X) ^ 2 := by
    have hm : A * W * |Real.sinh u| ≤ (M * X) ^ 2 := by
      calc
        _ ≤ M * (M * X) * X := by gcongr
        _ = _ := by ring
    nlinarith
  have hcoeff0 : A * |Real.sinh u| + A ^ 2 * |Real.sinh u| ^ 2 ≤ 2 * (M * X) ^ 2 := by
    have hm : A * |Real.sinh u| ≤ M * X := mul_le_mul hA hS (abs_nonneg _) (by positivity)
    have hs2 := pow_le_pow_left₀ (mul_nonneg hA0 (abs_nonneg _)) hm 2
    nlinarith
  have hsecond : ‖watsonSecondKernel ν b t u‖ ≤ 5 * (M * X) ^ 2 * B := by
    unfold watsonSecondKernel
    rw [norm_mul, norm_watsonPhase, one_mul]
    calc
      _ ≤ ‖(W : ℂ) ^ 2 / 4 * BesselConnection.secondDerivative (2 * ν) W‖ +
          ‖((W : ℂ) / 4 + Complex.I * (A : ℂ) * W * (Real.sinh u : ℂ)) *
            BesselConnection.firstDerivative (2 * ν) W‖ +
          ‖(Complex.I * (A : ℂ) * (Real.sinh u : ℂ) -
            (A : ℂ) ^ 2 * (Real.sinh u : ℂ) ^ 2) * BesselTransform.K (2 * ν) W‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ W ^ 2 / 4 * ‖BesselConnection.secondDerivative (2 * ν) W‖ +
          (W / 4 + A * W * |Real.sinh u|) * ‖BesselConnection.firstDerivative (2 * ν) W‖ +
          (A * |Real.sinh u| + A ^ 2 * |Real.sinh u| ^ 2) * ‖BesselTransform.K (2 * ν) W‖ := by
        simp only [norm_mul, norm_div, norm_pow]
        apply add_le_add
        · apply add_le_add
          · simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0]
            norm_num
          · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            convert! norm_add_le ((W : ℂ) / 4)
              (Complex.I * (A : ℂ) * W * (Real.sinh u : ℂ)) using 1 <;>
              norm_num only [norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg hW0, abs_of_nonneg hA0, one_mul,
                show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
        · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          convert! norm_sub_le (Complex.I * (A : ℂ) * (Real.sinh u : ℂ))
            ((A : ℂ) ^ 2 * (Real.sinh u : ℂ) ^ 2) using 1 <;>
            simp only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hA0, one_mul]
      _ ≤ (M * X) ^ 2 * B + (2 * (M * X) ^ 2) * B + (2 * (M * X) ^ 2) * B := by
        apply add_le_add
        · apply add_le_add
          · exact mul_le_mul (by nlinarith [pow_le_pow_left₀ hW0 hW 2]) h2
              (norm_nonneg _) (by positivity)
          · exact mul_le_mul hcoeff1 h1 (norm_nonneg _) (by positivity)
        · exact mul_le_mul hcoeff0 h0 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have htarget : (10 * M ^ 2 * watsonBoundConstant (2 * ν) c) * watsonEnvelope c u =
      10 * M ^ 2 * X ^ 2 * B := by unfold watsonEnvelope X B; ring
  simp only [htarget]
  refine ⟨?_, hfirst.trans ?_, hsecond.trans ?_⟩
  · unfold watsonKernel
    rw [norm_mul, norm_watsonPhase, one_mul]
    change ‖BesselTransform.K (2 * ν) W‖ ≤ 10 * M ^ 2 * X ^ 2 * B
    exact h0.trans (show B ≤ 10 * M ^ 2 * X ^ 2 * B by nlinarith [mul_nonneg hsmall hB])
  · nlinarith [mul_nonneg (show 0 ≤ 10 * (M * X) ^ 2 - 2 * M * X by nlinarith) hB]
  · nlinarith [mul_nonneg (sq_nonneg (M * X)) hB]

theorem watson_local_integrable_bound (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ∃ (S : Set ℝ) (bound : ℝ → ℝ), S ∈ 𝓝 t ∧ Integrable bound ∧
      ∀ s ∈ S, ∀ u : ℝ,
        ‖watsonKernel ν b s u‖ ≤ bound u ∧
        ‖watsonFirstKernel ν b s u‖ ≤ bound u ∧
        ‖watsonSecondKernel ν b s u‖ ≤ bound u := by
  let c := watsonC b t / 2
  let M := 1 + watsonC b t + watsonA b t
  have hC0 : 0 < watsonC b t := by unfold watsonC; positivity
  have hA0 : 0 < watsonA b t := by unfold watsonA; positivity
  have hc : 0 < c := half_pos hC0
  have hM : 1 ≤ M := by dsimp [M]; linarith
  let S := {s : ℝ | c ≤ watsonC b s ∧ watsonC b s ≤ M ∧ watsonA b s ≤ M}
  have hCn : {s : ℝ | watsonC b s ∈ Ioo c M} ∈ 𝓝 t := by
    exact (hasDerivAt_watsonC b t).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by dsimp [c]; linarith) (by dsimp [M]; linarith))
  have hAn : {s : ℝ | watsonA b s ∈ Iio M} ∈ 𝓝 t := by
    exact (hasDerivAt_watsonA b t).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by dsimp [M]; linarith))
  have hS : S ∈ 𝓝 t := by
    filter_upwards [hCn, hAn] with s hcs has
    exact ⟨hcs.1.le, hcs.2.le, has.le⟩
  refine ⟨S, fun u => (10 * M ^ 2 * watsonBoundConstant (2 * ν) c) *
      watsonEnvelope c u, hS, (integrable_watsonEnvelope hc).const_mul _, ?_⟩
  intro s hs u
  exact watson_kernels_uniform_bound ν hb hc hM hs.1 hs.2.1 hs.2.2 u

theorem watson_kernels_integrable (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Integrable (watsonKernel ν b t) ∧ Integrable (watsonFirstKernel ν b t) ∧
      Integrable (watsonSecondKernel ν b t) := by
  obtain ⟨S, bound, hS, hbound, hnorm⟩ := watson_local_integrable_bound ν hb t
  have ht : t ∈ S := mem_of_mem_nhds hS
  exact ⟨hbound.mono' (continuous_watsonKernel ν hb t).aestronglyMeasurable
      (Eventually.of_forall (fun u => (hnorm t ht u).1)),
    hbound.mono' (continuous_watsonFirstKernel ν hb t).aestronglyMeasurable
      (Eventually.of_forall (fun u => (hnorm t ht u).2.1)),
    hbound.mono' (continuous_watsonSecondKernel ν hb t).aestronglyMeasurable
      (Eventually.of_forall (fun u => (hnorm t ht u).2.2))⟩

def watsonIntegral (ν : ℂ) (b t : ℝ) : ℂ := ∫ u : ℝ, watsonKernel ν b t u
def watsonFirstIntegral (ν : ℂ) (b t : ℝ) : ℂ := ∫ u : ℝ, watsonFirstKernel ν b t u
def watsonSecondIntegral (ν : ℂ) (b t : ℝ) : ℂ := ∫ u : ℝ, watsonSecondKernel ν b t u

theorem hasDerivAt_watsonIntegral (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (watsonIntegral ν b) (watsonFirstIntegral ν b t) t := by
  obtain ⟨S, bound, hS, hbound, hnorm⟩ := watson_local_integrable_bound ν hb t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s u => watsonKernel ν b s u)
    (F' := fun s u => watsonFirstKernel ν b s u) hS
    (Eventually.of_forall (fun s => (continuous_watsonKernel ν hb s).aestronglyMeasurable))
    (watson_kernels_integrable ν hb t).1
    (continuous_watsonFirstKernel ν hb t).aestronglyMeasurable
    (Eventually.of_forall (fun u s hs => (hnorm s hs u).2.1)) hbound
    (Eventually.of_forall (fun u s _ => hasDerivAt_watsonKernel ν hb s u))).2

theorem hasDerivAt_watsonFirstIntegral (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (watsonFirstIntegral ν b) (watsonSecondIntegral ν b t) t := by
  obtain ⟨S, bound, hS, hbound, hnorm⟩ := watson_local_integrable_bound ν hb t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s u => watsonFirstKernel ν b s u)
    (F' := fun s u => watsonSecondKernel ν b s u) hS
    (Eventually.of_forall (fun s => (continuous_watsonFirstKernel ν hb s).aestronglyMeasurable))
    (watson_kernels_integrable ν hb t).2.1
    (continuous_watsonSecondKernel ν hb t).aestronglyMeasurable
    (Eventually.of_forall (fun u s hs => (hnorm s hs u).2.2)) hbound
    (Eventually.of_forall (fun u s _ => hasDerivAt_watsonFirstKernel ν hb s u))).2

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/WatsonODE.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def watsonFlux (ν : ℂ) (b t u : ℝ) : ℂ :=
  watsonPhase b t u * (Complex.I * (watsonA b t : ℂ) * (Real.cosh u : ℂ) *
    BesselTransform.K (2 * ν) (watsonArgument b t u))

lemma watsonC_sq (b t : ℝ) : watsonC b t ^ 2 = 4 * b * watsonA b t := by
  have he : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  unfold watsonC watsonA
  rw [mul_pow, mul_pow, he]
  ring

lemma hasDerivAt_watsonFlux (ν : ℂ) {b : ℝ} (hb : 0 < b) (t u : ℝ) :
    HasDerivAt (watsonFlux ν b t)
      (watsonSecondKernel ν b t u -
        ((watsonA b t : ℂ) ^ 2 + ν ^ 2) * watsonKernel ν b t u) u := by
  have hx : 0 < watsonArgument b t u := by
    unfold watsonArgument watsonC; positivity
  have hW : HasDerivAt (watsonArgument b t)
      (watsonC b t * Real.sinh u) u := (Real.hasDerivAt_cosh u).const_mul _
  have hP : HasDerivAt (watsonPhase b t)
      (watsonPhase b t u * (Complex.I * ((watsonA b t - b : ℝ) : ℂ) *
        (Real.cosh u : ℂ))) u := by
    convert! ((((Real.hasDerivAt_sinh u).const_mul (watsonA b t - b)).ofReal_comp).const_mul
      Complex.I).cexp using 1 <;>
      simp only [watsonPhase, Complex.ofReal_mul] <;> ring
  have hK := (BesselConnection.hasDerivAt_K (2 * ν) hx).scomp u hW
  have h := hP.mul (((Real.hasDerivAt_cosh u).ofReal_comp.const_mul
    (Complex.I * (watsonA b t : ℂ))).mul hK)
  convert! h using 1
  have he := BesselConnection.K_bessel_equation (2 * ν) hx
  have hc : (watsonC b t : ℂ) ^ 2 = 4 * (b : ℂ) * (watsonA b t : ℂ) := by
    exact_mod_cast watsonC_sq b t
  have hu : (Real.cosh u : ℂ) ^ 2 - (Real.sinh u : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq u
  dsimp only [watsonSecondKernel, watsonKernel, watsonArgument] at *
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub,
    Function.comp_apply, Complex.ofReal_div, Complex.ofReal_ofNat, Pi.mul_apply] at *
  simp only [watsonArgument, Complex.I_sq] at *
  linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
    (watsonPhase b t u / 4) * he +
    (watsonPhase b t u * (watsonA b t : ℂ) ^ 2 *
      BesselTransform.K (2 * ν) ((watsonC b t) * Real.cosh u)) * hu +
    (watsonPhase b t u * (Real.cosh u : ℂ) ^ 2 / 4 *
      BesselTransform.K (2 * ν) ((watsonC b t) * Real.cosh u)) * hc

lemma watsonFlux_norm_bound (ν : ℂ) {b : ℝ} (hb : 0 < b) (t u : ℝ) :
    ‖watsonFlux ν b t u‖ ≤
      (watsonA b t * watsonBoundConstant (2 * ν) (watsonC b t)) *
        (Real.cosh u * Real.exp (-(watsonC b t / 2) * Real.cosh u)) := by
  have ha : 0 ≤ watsonA b t := by unfold watsonA; positivity
  have hc : 0 < watsonC b t := by unfold watsonC; positivity
  have hk := (nAtiveK_cosh_uniform_bounds (2 * ν) hc le_rfl u).1
  unfold watsonFlux
  rw [norm_mul, norm_watsonPhase, one_mul]
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_pos (Real.cosh_pos u), one_mul]
  calc
    _ ≤ (watsonA b t * Real.cosh u) *
        (watsonBoundConstant (2 * ν) (watsonC b t) *
          Real.exp (-(watsonC b t / 2) * Real.cosh u)) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by ring

lemma watsonFlux_tendsto_zero (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Tendsto (watsonFlux ν b t) atBot (𝓝 0) ∧
      Tendsto (watsonFlux ν b t) atTop (𝓝 0) := by
  have hc : 0 < watsonC b t / 2 := by unfold watsonC; positivity
  have hbase : Tendsto (fun x : ℝ => x * Real.exp (-(watsonC b t / 2) * x))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (watsonC b t / 2) hc
  have hcoshbot : Tendsto Real.cosh atBot atTop := by
    simpa only [Function.comp_def, Real.cosh_neg] using
      BesselTransform.tendsto_cosh_atTop_local.comp tendsto_neg_atBot_atTop
  have htop := (hbase.comp BesselTransform.tendsto_cosh_atTop_local).const_mul
    (watsonA b t * watsonBoundConstant (2 * ν) (watsonC b t))
  have hbot := (hbase.comp hcoshbot).const_mul
    (watsonA b t * watsonBoundConstant (2 * ν) (watsonC b t))
  simp only [mul_zero] at htop hbot
  exact ⟨squeeze_zero_norm' (Eventually.of_forall (watsonFlux_norm_bound ν hb t)) hbot,
    squeeze_zero_norm' (Eventually.of_forall (watsonFlux_norm_bound ν hb t)) htop⟩

theorem watsonIntegral_ODE (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    watsonSecondIntegral ν b t =
      ((watsonA b t : ℂ) ^ 2 + ν ^ 2) * watsonIntegral ν b t := by
  obtain ⟨h0, _, h2⟩ := watson_kernels_integrable ν hb t
  obtain ⟨hbot, htop⟩ := watsonFlux_tendsto_zero ν hb t
  have hi := integral_of_hasDerivAt_of_tendsto (hasDerivAt_watsonFlux ν hb t)
    (h2.sub (h0.const_mul ((watsonA b t : ℂ) ^ 2 + ν ^ 2))) hbot htop
  rw [integral_sub h2 (h0.const_mul _), integral_const_mul, sub_self] at hi
  exact sub_eq_zero.mp hi

theorem hasDerivAt_watsonFirstIntegral_ODE (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (watsonFirstIntegral ν b)
      (((watsonA b t : ℂ) ^ 2 + ν ^ 2) * watsonIntegral ν b t) t := by
  rw [← watsonIntegral_ODE ν hb t]
  exact hasDerivAt_watsonFirstIntegral ν hb t

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/WatsonInitial.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

private lemma pkd93044_doubledFirst_bound (ν : ℂ) {b x : ℝ} (hb : 0 < b) (hbx : b / 2 ≤ x)
    (u : ℝ) :
    ‖(2 * Real.cosh u : ℂ) * BesselConnection.firstDerivative (2 * ν) (2 * x * Real.cosh u)‖ ≤
      (2 * watsonBoundConstant (2 * ν) b) * watsonEnvelope b u := by
  have h := (nAtiveK_cosh_uniform_bounds (2 * ν) hb (by linarith : b ≤ 2 * x) u).2.1
  have hcosh : Real.cosh u ≤ Real.cosh u ^ 2 := by nlinarith [Real.one_le_cosh u]
  calc
    _ = (2 * Real.cosh u) * ‖BesselConnection.firstDerivative (2 * ν) (2 * x * Real.cosh u)‖ := by
      rw [norm_mul]
      norm_cast
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ (2 * Real.cosh u) * (watsonBoundConstant (2 * ν) b *
        Real.exp (-(b / 2) * Real.cosh u)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (2 * watsonBoundConstant (2 * ν) b) * watsonEnvelope b u := by
      unfold watsonEnvelope
      nlinarith [mul_le_mul_of_nonneg_right hcosh
        (mul_nonneg (watsonBoundConstant_pos (2 * ν) hb).le
          (Real.exp_pos (-(b / 2) * Real.cosh u)).le)]

set_option maxHeartbeats 1000000 in
theorem integrable_K_double_cosh_derivative (ν : ℂ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : ℝ => (2 * Real.cosh u : ℂ) *
      BesselConnection.firstDerivative (2 * ν) (2 * b * Real.cosh u)) := by
  have hcont := (continuous_KFirst_cosh (2 * ν) (mul_pos (by norm_num : (0 : ℝ) < 2) hb))
  have hm : Continuous (fun u : ℝ => (2 * Real.cosh u : ℂ) *
      BesselConnection.firstDerivative (2 * ν) (2 * b * Real.cosh u)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cosh)).mul hcont
  apply ((integrable_watsonEnvelope hb).const_mul
    (2 * watsonBoundConstant (2 * ν) b)).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall (pkd93044_doubledFirst_bound ν hb (by linarith))

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_integral_K_double_cosh (ν : ℂ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun x : ℝ => ∫ u : ℝ, BesselTransform.K (2 * ν) (2 * x * Real.cosh u))
      (∫ u : ℝ, (2 * Real.cosh u : ℂ) *
        BesselConnection.firstDerivative (2 * ν) (2 * b * Real.cosh u)) b := by
  have hn : Icc (b / 2) (2 * b) ∈ 𝓝 b := Icc_mem_nhds (by linarith) (by linarith)
  have hcont := continuous_KFirst_cosh (2 * ν) (mul_pos (by norm_num : (0 : ℝ) < 2) hb)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x u => BesselTransform.K (2 * ν) (2 * x * Real.cosh u))
    (F' := fun x u => (2 * Real.cosh u : ℂ) *
      BesselConnection.firstDerivative (2 * ν) (2 * x * Real.cosh u)) hn
    (by
      filter_upwards [hn] with x hx
      exact (continuous_K_cosh (2 * ν) (by linarith [hx.1] : 0 < 2 * x)).aestronglyMeasurable)
    (integrable_K_double_cosh ν hb) (integrable_K_double_cosh_derivative ν hb).aestronglyMeasurable
    (Eventually.of_forall (fun u x hx => pkd93044_doubledFirst_bound ν hb hx.1 u))
    ((integrable_watsonEnvelope hb).const_mul (2 * watsonBoundConstant (2 * ν) b))
    (Eventually.of_forall (fun u x hx => by
      have hx0 : 0 < 2 * x * Real.cosh u := mul_pos (by linarith [hx.1]) (Real.cosh_pos u)
      convert! (BesselConnection.hasDerivAt_K (2 * ν) hx0).scomp x
        (((hasDerivAt_id x).const_mul 2).mul_const (Real.cosh u)) using 1 <;>
        simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one] <;> ring))).2

theorem integral_K_double_cosh_derivative (ν : ℂ) {b : ℝ} (hb : 0 < b) :
    (∫ u : ℝ, (2 * Real.cosh u : ℂ) *
      BesselConnection.firstDerivative (2 * ν) (2 * b * Real.cosh u)) =
        2 * BesselTransform.K ν b * BesselConnection.firstDerivative ν b := by
  have heq : (fun x : ℝ => BesselTransform.K ν x * BesselTransform.K ν x) =ᶠ[𝓝 b]
      (fun x : ℝ => ∫ u : ℝ, BesselTransform.K (2 * ν) (2 * x * Real.cosh u)) := by
    filter_upwards [eventually_gt_nhds hb] with x hx
    exact K_mul_self_eq_integral_double_cosh ν hx
  have hK := BesselConnection.hasDerivAt_K ν hb
  have h := ((hasDerivAt_integral_K_double_cosh ν hb).congr_of_eventuallyEq heq).unique
    (hK.mul hK)
  simpa only [show BesselConnection.firstDerivative ν b * BesselTransform.K ν b +
      BesselTransform.K ν b * BesselConnection.firstDerivative ν b =
      2 * BesselTransform.K ν b * BesselConnection.firstDerivative ν b by ring] using h

theorem watsonIntegral_zero (ν : ℂ) {b : ℝ} (hb : 0 < b) :
    watsonIntegral ν b 0 = BesselTransform.K ν b * BesselTransform.K ν b := by
  simp only [watsonIntegral, watsonKernel, watsonPhase, watsonA, watsonArgument, watsonC,
    Real.exp_zero, mul_one, sub_self, zero_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, zero_div]
  exact (K_mul_self_eq_integral_double_cosh ν hb).symm

theorem watsonFirstIntegral_zero (ν : ℂ) {b : ℝ} (hb : 0 < b) :
    watsonFirstIntegral ν b 0 =
      (b : ℂ) * BesselTransform.K ν b * BesselConnection.firstDerivative ν b := by
  let even : ℝ → ℂ := fun u => ((b : ℂ) / 2) * ((2 * Real.cosh u : ℂ) *
    BesselConnection.firstDerivative (2 * ν) (2 * b * Real.cosh u))
  let odd : ℝ → ℂ := fun u => Complex.I * (b : ℂ) * (Real.sinh u : ℂ) *
    BesselTransform.K (2 * ν) (2 * b * Real.cosh u)
  have he : Integrable even := (integrable_K_double_cosh_derivative ν hb).const_mul _
  have heq : watsonFirstKernel ν b 0 = fun u => even u + odd u := by
    ext u
    simp only [watsonFirstKernel, watsonPhase, watsonA, watsonArgument, watsonC,
      Real.exp_zero, mul_one, sub_self, zero_mul, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, zero_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      even, odd]
    ring
  have ho : Integrable odd := by
    convert! (watson_kernels_integrable ν hb 0).2.1.sub he using 1
    ext u
    rw [heq]
    simp only [Pi.sub_apply]
    ring
  have hoddneg (u : ℝ) : odd (-u) = -odd u := by
    dsimp only [odd]
    rw [Real.sinh_neg, Real.cosh_neg, Complex.ofReal_neg]
    ring
  have hodd : (∫ u : ℝ, odd u) = 0 := by
    have h := integral_neg_eq_self odd volume
    simp_rw [hoddneg] at h
    rw [integral_neg] at h
    linear_combination -h / 2
  rw [watsonFirstIntegral, heq, integral_add he ho, hodd, add_zero]
  dsimp only [even]
  rw [integral_const_mul, integral_K_double_cosh_derivative ν hb]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/SpectralGap/FullCoefficients.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare SpectralProbe PoincareBound
open scoped ComplexConjugate

noncomputable section

theorem besselAverage_pos_all (r : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < besselAverage r u := by
  let f : ℝ → ℝ := fun s => probeR (s / u) * SpectralKernel.K r (2 * Real.pi * s) / s
  have hn : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hspos : 0 < s := hs
    exact div_nonneg (mul_nonneg (probeR_nonneg _)
      (SpectralKernel.K_pos r (show 0 < 2 * Real.pi * s by positivity)).le) hs.le
  have hne : (∫ s in Ioi (0 : ℝ), f s) ≠ 0 := by
    intro hz
    have hf0 := (integral_eq_zero_iff_of_nonneg_ae hn (integrable_besselAverage r hu)).mp hz
    have hp0 : (fun s : ℝ => probeR (s / u) / s) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
      filter_upwards [hf0, ae_restrict_mem measurableSet_Ioi] with s hs hspos
      have hspos' : 0 < s := hspos
      have hK := (SpectralKernel.K_pos r (show 0 < 2 * Real.pi * s by positivity)).ne'
      have hprod : probeR (s / u) * SpectralKernel.K r (2 * Real.pi * s) = 0 :=
        (div_eq_zero_iff.mp hs).resolve_right hspos'.ne'
      rw [(mul_eq_zero.mp hprod).resolve_right hK, zero_div]
      rfl
    have hm := scaledProbe_mass hu
    rw [integral_congr_ae hp0] at hm
    simp only [Pi.zero_apply, integral_zero] at hm
    norm_num at hm
  exact lt_of_le_of_ne (integral_nonneg_of_ae hn) hne.symm

theorem surfaceEigenvector_fourier_fullCoefficient {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    {n : ℤ} (hn : n ≠ 0) :
    heightFourierCoefficient (surfaceL2Lift u.val) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * exceptionalCoefficient hN u.val r n *
        (SpectralKernel.K r (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ) := by
  obtain ⟨ρ, hρ⟩ := SpectralKernel.surfaceEigenvector_fourier_eq_K hN u hr hr' heig hn
  have hp : inner ℂ u.val (singleVector hN n hn) = conj ρ * (besselAverage r (1 / 100) : ℂ) :=
    surfaceL2_inner_scaledPoincare_of_fourier_ae hN u.val n
      (fun s => SpectralKernel.K r (2 * Real.pi * s)) ρ (by norm_num) hn hρ
  have hA : (besselAverage r (1 / 100) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (besselAverage_pos_all r (by norm_num)).ne'
  have heq : exceptionalCoefficient hN u.val r n = ρ := by
    simp only [exceptionalCoefficient, dite_eq_right hn, hp, map_mul,
      Complex.conj_conj, Complex.conj_ofReal]
    exact mul_div_cancel_right₀ ρ hA
  simpa only [heq] using hρ

end

end Erdos287.SpectralGap
end

-- Source: Erdos287/TauCetiPort/Smooth/CoefficientBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare PoincareBound SpectralProbe
open scoped ComplexConjugate

noncomputable section

theorem singleVector_norm_sq_le {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ≠ 0) :
    ‖singleVector hN n hn‖ ^ 2 ≤
      (1 + 100 * Real.pi * (n.natAbs : ℝ) / N) * (5 / 3) := by
  classical
  let g := scaledProbe (1 / 100)
  have hnpos : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  let hφ := sqrtProfile_continuous (scaledProbe_continuous (1 / 100)) (n.natAbs : ℝ)
  let hb := div_pos (by norm_num : (0 : ℝ) < 1 / 100) hnpos
  let hcut : ∀ y, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 →
      (1 / 100) / (n.natAbs : ℝ) ≤ y ∧ y ≤ (2 * (1 / 100)) / (n.natAbs : ℝ) :=
    fun y hy => sqrtProfile_heightSupport hnpos
      (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1 / 100) hs) hy
  have h := combinationL2_synthesis_bound hN {n} (fun _ => 1)
    (fun _ => sqrtProfile g (n.natAbs : ℝ)) (fun _ _ => hφ) hb (fun _ _ => hcut)
  have he : combinationL2 hN {n} (fun _ => 1)
      (fun _ => sqrtProfile g (n.natAbs : ℝ)) (fun _ _ => hφ) hb (fun _ _ => hcut) =
      singleVector hN n hn := by
    unfold combinationL2 singleVector
    apply (MemLp.toLp_eq_toLp_iff _ _).mpr
    filter_upwards [] with q
    simp only [surfaceCombination, Finset.sum_singleton, one_mul]
    rfl
  rw [he] at h
  simp only [Finset.sum_singleton, norm_one, one_pow, one_mul] at h
  have hm := sqrtProfile_mass g hnpos
  rw [hm] at h
  have hconst : 1 + Real.pi / ((N : ℝ) * ((1 / 100) / (n.natAbs : ℝ))) =
      1 + 100 * Real.pi * (n.natAbs : ℝ) / N := by
    field_simp
  rw [hconst] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left (scaledProbe_logMass_le (by norm_num))
  positivity

def singleVectorGrowth (N : ℕ) : ℝ := 1 + (5 / 3) * (1 + 100 * Real.pi / N)

lemma singleVectorGrowth_pos (N : ℕ) : 0 < singleVectorGrowth N := by
  unfold singleVectorGrowth
  positivity

theorem singleVector_norm_le {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ≠ 0) :
    ‖singleVector hN n hn‖ ≤ singleVectorGrowth N * (1 + (n.natAbs : ℝ)) := by
  have h := singleVector_norm_sq_le hN hn
  have hm : (0 : ℝ) ≤ n.natAbs := Nat.cast_nonneg _
  have hn0 := norm_nonneg (singleVector hN n hn)
  have hsq := sq_nonneg (‖singleVector hN n hn‖ - 1)
  have hmul : 100 * Real.pi * (n.natAbs : ℝ) / N =
      (100 * Real.pi / N) * (n.natAbs : ℝ) := by ring
  rw [hmul] at h
  have hc : 0 ≤ 100 * Real.pi / N := by positivity
  unfold singleVectorGrowth
  nlinarith

theorem exceptionalCoefficient_norm_le {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) (n : ℤ) :
    ‖exceptionalCoefficient hN u r n‖ ≤
      (‖u‖ * singleVectorGrowth N / besselAverage r (1 / 100)) *
        (1 + (n.natAbs : ℝ)) := by
  have hB := SpectralGap.besselAverage_pos_all r (by norm_num : (0 : ℝ) < 1 / 100)
  by_cases hn : n = 0
  · subst n
    simpa [exceptionalCoefficient] using
      div_nonneg (mul_nonneg (norm_nonneg u) (singleVectorGrowth_pos N).le) hB.le
  · rw [exceptionalCoefficient, dite_eq_right hn, norm_div, Complex.norm_conj,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    apply (div_le_div_of_nonneg_right (norm_inner_le_norm _ _) hB.le).trans
    have hh := mul_le_mul_of_nonneg_left (singleVector_norm_le hN hn) (norm_nonneg u)
    convert div_le_div_of_nonneg_right hh hB.le using 1 <;> ring

end

end Erdos287.TauCetiPort.Smooth
end

-- Source: Erdos287/TauCetiPort/Smooth/KernelSmooth.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section


abbrev kernelProductMeasure : Measure (ℤ × ℝ) :=
  (Measure.count : Measure ℤ).prod (volume.restrict (Ici (0 : ℝ)))

lemma ae_kernelParameter_nonneg : ∀ᵐ p : ℤ × ℝ ∂kernelProductMeasure, 0 ≤ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  exact .of_forall fun _ => ae_restrict_mem measurableSet_Ici

lemma fourierKernelIntegrand_joint_contDiff (ρ : ℤ → ℂ) (r : ℝ) (n : ℤ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => fourierKernelIntegrand ρ r (n, p.1) p.2) := by
  simp only [fourierKernelIntegrand, decayPhase_apply, smul_eq_mul]
  have hp : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.1) := contDiff_fst
  have hre : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.re) :=
    Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.im) :=
    Complex.imCLM.contDiff.comp contDiff_snd
  have hcosh : ContDiff ℝ ∞ (fun p : ℝ × ℂ => ((Real.cosh (r * p.1) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cosh.comp (contDiff_const.mul hp))
  have hreal : ContDiff ℝ ∞ (fun p : ℝ × ℂ =>
      ((2 * Real.pi * (n.natAbs : ℝ) * Real.cosh p.1 * p.2.im : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (Real.contDiff_cosh.comp hp)).mul him)
  have himag : ContDiff ℝ ∞ (fun p : ℝ × ℂ =>
      ((2 * Real.pi * (n : ℝ) * p.2.re : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hre)
  exact (contDiff_const.mul hcosh).mul ((himag.mul contDiff_const).sub hreal).cexp

lemma fourierKernelIntegrand_jet_continuous (ρ : ℤ → ℂ) (r : ℝ) (k : ℕ) (z : ℂ) :
    Continuous (fun p : ℤ × ℝ => iteratedFDeriv ℝ k (fourierKernelIntegrand ρ r p) z) := by
  apply continuous_prod_of_discrete_left.mpr
  intro n
  have h := continuous_iteratedFDeriv_slice (fourierKernelIntegrand_joint_contDiff ρ r n) k
  simpa only [Function.comp_def] using h.comp (f := fun v : ℝ => (v, z))
    (show Continuous (fun v : ℝ => (v, z)) from continuous_id.prodMk continuous_const)

def fourierKIntegral (ρ : ℤ → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  ∫ p, fourierKernelIntegrand ρ r p z ∂kernelProductMeasure

theorem fourierKIntegral_contDiffOn {ρ : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ n, ‖ρ n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hρ0 : ρ 0 = 0)
    (r : ℝ) {b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ ∞ (fourierKIntegral ρ r) {z : ℂ | b < z.im} := by
  apply contDiffOn_integral_of_dominated (bound := kernelJetEnvelope C r b)
    (isOpen_lt continuous_const Complex.continuous_im) (fourierKernelIntegrand_contDiff ρ r)
    (fun k z => (fourierKernelIntegrand_jet_continuous ρ r k z).aestronglyMeasurable)
    (kernelJetEnvelope_integrable C r hb)
  intro k
  filter_upwards [ae_kernelParameter_nonneg] with p hp z hz
  exact fourierKernelIntegrand_jet_le hC hρ hρ0 hb k hp hz.le

theorem fourierKIntegral_contDiffAt {ρ : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ n, ‖ρ n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hρ0 : ρ 0 = 0)
    (r : ℝ) {z : ℂ} (hz : 0 < z.im) : ContDiffAt ℝ ∞ (fourierKIntegral ρ r) z := by
  exact (fourierKIntegral_contDiffOn hC hρ hρ0 r (half_pos hz)).contDiffAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by dsimp; linarith))

lemma fourierKernelIntegrand_integrable {ρ : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ n, ‖ρ n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hρ0 : ρ 0 = 0)
    (r : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun p => fourierKernelIntegrand ρ r p z) kernelProductMeasure := by
  apply (kernelJetEnvelope_integrable C r hz 0).mono'
  · have hcont : Continuous (fun p : ℤ × ℝ => fourierKernelIntegrand ρ r p z) := by
      apply continuous_prod_of_discrete_left.mpr
      intro n
      exact (fourierKernelIntegrand_joint_contDiff ρ r n).continuous.comp (f := fun v : ℝ => (v, z))
        (show Continuous (fun v : ℝ => (v, z)) from continuous_id.prodMk continuous_const)
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_kernelParameter_nonneg] with p hp
    simpa only [norm_iteratedFDeriv_zero] using
      fourierKernelIntegrand_jet_le hC hρ hρ0 hz 0 hp le_rfl

end

end Erdos287.TauCetiPort.Smooth
end

-- Source: Erdos287/TauCetiPort/Smooth/KernelSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set Filter MaassPoincare
open scoped ContDiff Topology

noncomputable section


lemma fourierKernelIntegrand_eq (ρ : ℤ → ℂ) (r : ℝ) (n : ℤ) (v : ℝ) (z : ℂ) :
    fourierKernelIntegrand ρ r (n, v) z = (ρ n * phase n z.re) *
      (SpectralKernel.integrand r (2 * Real.pi * (n.natAbs : ℝ) * z.im) v : ℂ) := by
  have hp : (((2 * Real.pi * (n : ℝ) * z.re : ℝ) : ℂ) * Complex.I) =
      (n : ℂ) * (2 * Real.pi * Complex.I) * (z.re : ℂ) := by push_cast; ring
  have hr : -((2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im : ℝ) : ℂ) =
      ((-(2 * Real.pi * (n.natAbs : ℝ) * z.im) * Real.cosh v : ℝ) : ℂ) := by
    push_cast
    ring
  change (ρ n * (Real.cosh (r * v) : ℂ)) * Complex.exp (decayPhase n v z) = _
  rw [decayPhase_apply, sub_eq_add_neg, Complex.exp_add, hp, hr, ← Complex.ofReal_exp]
  simp only [phase, SpectralKernel.integrand, Complex.ofReal_mul]
  ring

lemma integral_fourierKernelIntegrand (ρ : ℤ → ℂ) (r : ℝ) (n : ℤ) (z : ℂ) :
    (∫ v in Ici (0 : ℝ), fourierKernelIntegrand ρ r (n, v) z) =
      ρ n * (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * z.im) : ℂ) * phase n z.re := by
  simp_rw [fourierKernelIntegrand_eq]
  rw [integral_const_mul]
  have he : (∫ v in Ici (0 : ℝ),
      (SpectralKernel.integrand r (2 * Real.pi * (n.natAbs : ℝ) * z.im) v : ℂ)) =
      (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * z.im) : ℂ) := by
    exact integral_complex_ofReal
  calc
    _ = (ρ n * phase n z.re) *
        (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * z.im) : ℂ) :=
      congrArg (fun w : ℂ => (ρ n * phase n z.re) * w) he
    _ = _ := by ring

theorem fourierKIntegral_eq_tsum {ρ : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ n, ‖ρ n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hρ0 : ρ 0 = 0)
    (r : ℝ) {z : ℂ} (hz : 0 < z.im) :
    fourierKIntegral ρ r z = ∑' n : ℤ,
      ρ n * (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * z.im) : ℂ) * phase n z.re := by
  have hi := fourierKernelIntegrand_integrable hC hρ hρ0 r hz
  rw [fourierKIntegral, integral_prod _ hi, integral_countable hi.integral_prod_left]
  simp only [count_real_singleton, one_smul, integral_fourierKernelIntegrand]

theorem summable_fourierK_modes {ρ : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ n, ‖ρ n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hρ0 : ρ 0 = 0)
    (r : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℤ => ‖ρ n *
      (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * y) : ℂ)‖) := by
  have hi := (fourierKernelIntegrand_integrable hC hρ hρ0 r
    (z := (⟨0, y⟩ : ℂ)) hy).integral_prod_left
  rw [integrable_count_iff] at hi
  simpa only [integral_fourierKernelIntegrand, phase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using hi

end

end Erdos287.TauCetiPort.Smooth
end

-- Source: Erdos287/TauCetiPort/Smooth/Reconstruction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralProbe
open scoped ContDiff

noncomputable section


def exceptionalGrowth {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) : ℝ :=
  ‖u‖ * singleVectorGrowth N / besselAverage r (1 / 100)

lemma exceptionalGrowth_nonneg {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) : 0 ≤ exceptionalGrowth hN u r := by
  exact div_nonneg (mul_nonneg (norm_nonneg u) (singleVectorGrowth_pos N).le)
    (SpectralGap.besselAverage_pos_all r (by norm_num)).le

lemma exceptionalCoefficient_zero {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) : exceptionalCoefficient hN u r 0 = 0 := by
  simp [exceptionalCoefficient]

def exceptionalFourierReconstruction {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) (z : UpperHalfPlane) : ℂ :=
  (Real.sqrt z.im : ℂ) * fourierKIntegral (exceptionalCoefficient hN u r) r z

theorem exceptionalFourierReconstruction_coordinateSmooth {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) : CoordinateSmooth (exceptionalFourierReconstruction hN u r) := by
  intro z
  have hK := fourierKIntegral_contDiffAt (exceptionalGrowth_nonneg hN u r)
    (exceptionalCoefficient_norm_le hN u r) (exceptionalCoefficient_zero hN u r) r (z := (z : ℂ)) z.im_pos
  have hsqrt : ContDiffAt ℝ ∞ (fun w : ℂ => (Real.sqrt w.im : ℂ)) (z : ℂ) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (z : ℂ)
      ((Real.contDiffAt_sqrt z.im_pos.ne').comp (z : ℂ) Complex.imCLM.contDiff.contDiffAt)
  apply (hsqrt.mul hK).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds (Set.mem_setOf.mpr z.im_pos)] with w hw
  simp only [exceptionalFourierReconstruction, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  rfl

theorem exceptionalFourierReconstruction_eq_tsum {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) (z : UpperHalfPlane) :
    exceptionalFourierReconstruction hN u r z = ∑' n : ℤ,
      ((Real.sqrt z.im : ℂ) * exceptionalCoefficient hN u r n *
        (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * z.im) : ℂ)) * phase n z.re := by
  rw [exceptionalFourierReconstruction, fourierKIntegral_eq_tsum (exceptionalGrowth_nonneg hN u r)
    (exceptionalCoefficient_norm_le hN u r) (exceptionalCoefficient_zero hN u r) r z.im_pos,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  ring

theorem exceptionalFourierReconstruction_summable {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℤ => ‖(Real.sqrt y : ℂ) * exceptionalCoefficient hN u r n *
      (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * y) : ℂ)‖) := by
  have h := Summable.mul_left ‖(Real.sqrt y : ℂ)‖
    (summable_fourierK_modes (exceptionalGrowth_nonneg hN u r)
      (exceptionalCoefficient_norm_le hN u r) (exceptionalCoefficient_zero hN u r) r hy)
  simpa only [norm_mul, mul_assoc] using h

end

end Erdos287.TauCetiPort.Smooth
end

-- Source: Erdos287/TauCetiPort/SmoothBridge/SeriesFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.SmoothBridge

open MeasureTheory Set MaassPoincare

noncomputable section

lemma phase_norm (n : ℤ) (x : ℝ) : ‖phase n x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem integral_phase_series_mul {c : ℤ → ℂ} (hc : Summable (fun n => ‖c n‖)) (m : ℤ) :
    (∫ x in (0 : ℝ)..1, (∑' n : ℤ, c n * phase n x) * phase (-m) x) = c m := by
  let f : ℤ → ℝ → ℂ := fun n x => c n * phase n x * phase (-m) x
  have hnorm (n : ℤ) (x : ℝ) : ‖f n x‖ = ‖c n‖ := by
    simp only [f, norm_mul, phase_norm, mul_one]
  have hsum (x : ℝ) : Summable (fun n => f n x) := by
    apply Summable.of_norm
    simpa only [hnorm] using hc
  have hi : HasSum (fun n => ∫ x in (0 : ℝ)..1, f n x)
      (∫ x in (0 : ℝ)..1, ∑' n : ℤ, f n x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n (_ : ℝ) => ‖c n‖)
    · intro n
      exact ((continuous_const.mul (phase_continuous n)).mul
        (phase_continuous (-m))).aestronglyMeasurable
    · intro n
      exact Filter.Eventually.of_forall (fun x _ => (hnorm n x).le)
    · exact Filter.Eventually.of_forall (fun _ _ => hc)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall (fun x _ => (hsum x).hasSum)
  have hterm (n : ℤ) : (∫ x in (0 : ℝ)..1, f n x) = if n = m then c n else 0 := by
    have he : f n = fun x => c n * phase (n + -m) x := by
      funext x
      change c n * phase n x * phase (-m) x = c n * phase (n + -m) x
      rw [mul_assoc, phase_mul]
    rw [he, intervalIntegral.integral_const_mul, integral_phase]
    by_cases hnm : n = m
    · simp [hnm]
    · have hn : n + -m ≠ 0 := by omega
      simp [hnm, hn]
  have he := hi.tsum_eq
  simp only [hterm, tsum_ite_eq] at he
  calc
    _ = ∫ x in (0 : ℝ)..1, ∑' n : ℤ, f n x := by
      apply intervalIntegral.integral_congr
      intro x _
      exact (tsum_mul_right (f := fun n : ℤ => c n * phase n x) (a := phase (-m) x)).symm
    _ = c m := he.symm

theorem periodic_of_eq_phase_series {F : UpperHalfPlane → ℂ} (c : ℤ → ℝ → ℂ)
    (hF : ∀ z, F z = ∑' n : ℤ, c n z.im * phase n z.re) :
    ∀ (k : ℤ) z, F ((k : ℝ) +ᵥ z) = F z := by
  intro k z
  rw [hF, hF]
  simp only [UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_re]
  apply tsum_congr
  intro n
  rw [add_comm (k : ℝ) z.re, phase_add_int]

theorem heightFourierCoefficient_eq_of_horocycle_phase_series {F : UpperHalfPlane → ℂ}
    {y : ℝ} (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖))
    (hF : ∀ x : ℝ, F (UpperHalfPlane.ofComplex ⟨x, y⟩) = ∑' n : ℤ, c n * phase n x)
    (m : ℤ) : heightFourierCoefficient F m y = c m := by
  unfold heightFourierCoefficient
  simp_rw [hF]
  exact integral_phase_series_mul hc m

theorem heightFourierCoefficient_eq_of_phase_series {F : UpperHalfPlane → ℂ}
    (c : ℤ → ℝ → ℂ) (hF : ∀ z, F z = ∑' n : ℤ, c n z.im * phase n z.re)
    {y : ℝ} (hy : 0 < y) (hc : Summable (fun n => ‖c n y‖)) (m : ℤ) :
    heightFourierCoefficient F m y = c m y := by
  apply heightFourierCoefficient_eq_of_horocycle_phase_series (fun n => c n y) hc
  intro x
  rw [hF, UpperHalfPlane.ofComplex_apply_of_im_pos hy]
  rfl

end

end Erdos287.TauCetiPort.SmoothBridge
end
end

-- Source: Erdos287/TauCetiPort/Smooth/Representative.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralProbe
open scoped ContDiff

noncomputable section


def exceptionalReconstructionCoefficient {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) (n : ℤ) (y : ℝ) : ℂ :=
  (Real.sqrt y : ℂ) * exceptionalCoefficient hN u r n *
    (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * y) : ℂ)

lemma exceptionalFourierReconstruction_periodic {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) :
    ∀ (k : ℤ) z, exceptionalFourierReconstruction hN u r ((k : ℝ) +ᵥ z) =
      exceptionalFourierReconstruction hN u r z :=
  SmoothBridge.periodic_of_eq_phase_series (exceptionalReconstructionCoefficient hN u r)
    (exceptionalFourierReconstruction_eq_tsum hN u r)

lemma exceptionalFourierReconstruction_fourier {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) {y : ℝ} (hy : 0 < y) (n : ℤ) :
    heightFourierCoefficient (exceptionalFourierReconstruction hN u r) n y =
      exceptionalReconstructionCoefficient hN u r n y :=
  SmoothBridge.heightFourierCoefficient_eq_of_phase_series
    (exceptionalReconstructionCoefficient hN u r)
    (exceptionalFourierReconstruction_eq_tsum hN u r) hy
    (exceptionalFourierReconstruction_summable hN u r hy) n

lemma smoothL2Embedding_eq_of_ae_surfaceL2Lift {N : ℕ}
    (u : Lp ℂ 2 (quotientArea N)) (F : smoothL2Domain N)
    (hF : F.val =ᵐ[volume] surfaceL2Lift u) : smoothL2Embedding N F = u := by
  have hFm : Measurable (smoothSurfaceFunction F) :=
    measurable_from_quotient.mpr F.property.2.1.continuous.measurable
  have hq : smoothSurfaceFunction F =ᵐ[quotientArea N] surfaceL2MeasurableRep u := by
    apply (ae_map_iff (show Measurable (surfaceProjection N) from measurable_quotient_mk'').aemeasurable
      (measurableSet_eq_fun hFm (surfaceL2MeasurableRep_measurable u))).mpr
    exact ae_restrict_of_ae hF
  apply Lp.ext
  filter_upwards [(smoothSurfaceFunction_memLp F).coeFn_toLp, hq,
    surfaceL2MeasurableRep_ae u] with q hF hq hu
  change smoothL2Embedding N F q = smoothSurfaceFunction F q at hF
  exact hF.trans (hq.trans hu.symm)

end

end Erdos287.TauCetiPort.Smooth
end

-- Source: Erdos287/TauCetiPort/Smooth/ZeroEigenvalue/Fourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralProbe PoincareBound
open scoped ComplexConjugate

noncomputable section


theorem zeroEigenvector_singleVector_pairing {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (heig : surfaceLaplacian hN u = 0)
    {n : ℤ} (hn : n ≠ 0) : inner ℂ u.val (singleVector hN n hn) = 0 := by
  have hm : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  exact zeroEigenvector_poincare_pairing hN u heig hn
    (sqrtProfile_continuous (scaledProbe_continuous (1 / 100)) _)
    (div_pos (by norm_num : (0 : ℝ) < 1 / 100) hm)
    (div_le_div_of_nonneg_right (by norm_num : (1 / 100 : ℝ) ≤ 2 * (1 / 100)) hm.le)
    (fun y hy => sqrtProfile_heightSupport hm
      (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1 / 100) hs) hy)

theorem zeroEigenvector_exceptionalCoefficient_eq_zero {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (heig : surfaceLaplacian hN u = 0) (r : ℝ) (n : ℤ) :
    exceptionalCoefficient hN u.val r n = 0 := by
  by_cases hn : n = 0
  · subst n
    simp [exceptionalCoefficient]
  · simp only [exceptionalCoefficient, dite_eq_right hn,
      zeroEigenvector_singleVector_pairing hN u heig hn, map_zero, zero_div]

theorem zeroEigenvector_fourier_eq_zero {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (heig : surfaceLaplacian hN u = 0)
    {n : ℤ} (hn : n ≠ 0) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y = 0 := by
  have he : surfaceLaplacian hN u = ((1 / 4 - (1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) • u.val := by
    simpa only [show (1 / 4 - (1 / 2 : ℝ) ^ 2 : ℝ) = 0 by norm_num,
      Complex.ofReal_zero, zero_smul] using heig
  have hcoeff := SpectralGap.surfaceEigenvector_fourier_fullCoefficient hN u
    (r := 1 / 2) (by norm_num) (by norm_num) he hn
  have hae := (ae_restrict_iff' measurableSet_Ioi).mp hcoeff
  filter_upwards [hae] with y hy hypos
  rw [hy hypos, zeroEigenvector_exceptionalCoefficient_eq_zero hN u heig, mul_zero, zero_mul]

theorem surface_zero_eigengraph_fourier_eq_zero {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (heig : (u, 0) ∈ (surfaceLaplacian hN).graph)
    {n : ℤ} (hn : n ≠ 0) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u) n y = 0 := by
  have hd := LinearPMap.mem_domain_of_mem_graph heig
  have he : surfaceLaplacian hN ⟨u, hd⟩ = 0 := ((LinearPMap.image_iff hd).mpr heig).symm
  exact zeroEigenvector_fourier_eq_zero hN ⟨u, hd⟩ he hn

end

end Erdos287.TauCetiPort.Smooth
end

