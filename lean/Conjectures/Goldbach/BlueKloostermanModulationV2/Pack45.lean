import Mathlib.Analysis.Complex.Convex
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack27
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack35
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack41
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack43
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack44

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 45 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/DoubleHeight/SameSignWatsonGeometry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial
open scoped Topology ContDiff


set_option maxHeartbeats 1600000 in
lemma geometricWatson_sum_eq_sqrt {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (s : ℝ) :
    2 * Real.pi * (r + geometricWatsonC x s / r) =
      Real.sqrt ((geometricWatsonP x s) ^ 2 +
        (2 * Real.pi * rationalDifference (geometricWatsonC x s) r) ^ 2) := by
  have hc := geometricWatsonC_pos hx s
  have hleft : 0 < 2 * Real.pi * (r + geometricWatsonC x s / r) := by positivity
  have hsq : (2 * Real.pi * (r + geometricWatsonC x s / r)) ^ 2 =
      (geometricWatsonP x s) ^ 2 +
        (2 * Real.pi * rationalDifference (geometricWatsonC x s) r) ^ 2 := by
    unfold rationalDifference geometricWatsonC
    field_simp
    <;> ring
  have hroot := Real.sq_sqrt (show 0 ≤ (geometricWatsonP x s) ^ 2 +
    (2 * Real.pi * rationalDifference (geometricWatsonC x s) r) ^ 2 by positivity)
  have hroot0 := Real.sqrt_nonneg ((geometricWatsonP x s) ^ 2 +
    (2 * Real.pi * rationalDifference (geometricWatsonC x s) r) ^ 2)
  nlinarith only [hsq, hroot, hroot0, hleft]

set_option maxHeartbeats 1600000 in
theorem doubleGeometricKernel_cutoffWatson_sameSign {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x r : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) (hr : 0 < r) (s : ℝ) :
    doubleGeometricKernel (cutoffWatsonSchwartz hφ hl hD hcut) 1 1 x (r, s) =
      (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
        ((2 * Real.pi * (1 + geometricWatsonC x s / r ^ 2) : ℝ) •
          (φ (geometricWatsonP x s) *
            watsonCutoff ((2 * Real.pi * rationalDifference (geometricWatsonC x s) r) / D) *
            Complex.exp (Complex.I * (s : ℂ) *
              (Real.sqrt ((geometricWatsonP x s) ^ 2 +
                (2 * Real.pi * rationalDifference (geometricWatsonC x s) r) ^ 2) : ℂ)))) := by
  let P := geometricWatsonP x s
  let c := geometricWatsonC x s
  have hP : 0 < P := geometricWatsonP_pos hx s
  have hc : 0 < c := geometricWatsonC_pos hx s
  have ha : 0 < 2 * Real.pi * r := by positivity
  have hb : 0 < 2 * Real.pi * (c / r) := by positivity
  have hz : (x / (4 * Real.pi)) ^ 2 / (r * (1 + s ^ 2)) = c / r := by
    dsimp only [c]
    rw [geometricWatsonC_eq]
    field_simp
  have hs : P ^ 2 = 4 * (2 * Real.pi * r) * (2 * Real.pi * (c / r)) := by
    dsimp only [c, geometricWatsonC, P]
    field_simp
    <;> ring
  have hd : 2 * Real.pi * r - 2 * Real.pi * (c / r) = 2 * Real.pi * rationalDifference c r := by
    unfold rationalDifference
    ring
  rw [doubleGeometricKernel, if_pos hr, cutoffWatsonSchwartz_apply, hz,
    cutoffWatsonLogKernel_physical φ D ha hb hP hs, hd]
  have hphase : (2 * Real.pi * Complex.I) * (((s * (1 * r + 1 * (c / r)) : ℝ) : ℂ)) =
      Complex.I * (s : ℂ) *
        (Real.sqrt (P ^ 2 + (2 * Real.pi * rationalDifference c r) ^ 2) : ℂ) := by
    rw [← geometricWatson_sum_eq_sqrt hx hr s]
    push_cast
    ring
  rw [hphase]
  have hscalar : 1 / (r * Real.sqrt (1 + s ^ 2)) *
      ((2 * Real.pi * r + 2 * Real.pi * (c / r)) / Real.pi ^ 2) =
      1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) * (2 * Real.pi * (1 + c / r ^ 2)) := by
    field_simp
    <;> ring
  simp only [Complex.real_smul, smul_eq_mul]
  simp only [← mul_assoc]
  rw [← Complex.ofReal_mul, hscalar, Complex.ofReal_mul]

set_option maxHeartbeats 1600000 in
theorem integral_doubleGeometricKernel_cutoffWatson_sameSign {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) (s : ℝ) :
    (∫ r in Ioi (0 : ℝ), doubleGeometricKernel (cutoffWatsonSchwartz hφ hl hD hcut) 1 1 x (r, s)) =
      (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
        (φ (geometricWatsonP x s) *
          ∫ d : ℝ, watsonCutoff (d / D) *
            Complex.exp (Complex.I * (s : ℂ) *
              (Real.sqrt ((geometricWatsonP x s) ^ 2 + d ^ 2) : ℂ))) := by
  calc
    _ = ∫ r in Ioi (0 : ℝ), (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
        ((2 * Real.pi * (1 + geometricWatsonC x s / r ^ 2) : ℝ) •
          (φ (geometricWatsonP x s) *
            watsonCutoff ((2 * Real.pi * rationalDifference (geometricWatsonC x s) r) / D) *
            Complex.exp (Complex.I * (s : ℂ) *
              (Real.sqrt ((geometricWatsonP x s) ^ 2 +
                (2 * Real.pi * rationalDifference (geometricWatsonC x s) r) ^ 2) : ℂ)))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact doubleGeometricKernel_cutoffWatson_sameSign hφ hl hD hcut hx hr s
    _ = (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) • ∫ d : ℝ,
        φ (geometricWatsonP x s) * watsonCutoff (d / D) *
          Complex.exp (Complex.I * (s : ℂ) *
            (Real.sqrt ((geometricWatsonP x s) ^ 2 + d ^ 2) : ℂ)) := by
      rw [integral_smul, integral_scaled_rationalDifference
        (fun d ↦ φ (geometricWatsonP x s) * watsonCutoff (d / D) *
          Complex.exp (Complex.I * (s : ℂ) *
            (Real.sqrt ((geometricWatsonP x s) ^ 2 + d ^ 2) : ℂ)))
        (geometricWatsonC_pos hx s) (by positivity : 0 < 2 * Real.pi)]
    _ = _ := by
      simp_rw [mul_assoc (φ (geometricWatsonP x s))]
      rw [integral_const_mul]

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/SameSignWatsonProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped Topology ContDiff


def cutoffSameSignWatsonProfile (φ : ℝ → ℂ) (D x : ℝ) : ℂ :=
  ∫ s : ℝ, (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
    (φ (geometricWatsonP x s) * ∫ d : ℝ, watsonCutoff (d / D) *
      Complex.exp (Complex.I * (s : ℂ) *
        (Real.sqrt ((geometricWatsonP x s) ^ 2 + d ^ 2) : ℂ)))

theorem doubleGeometricProfile_cutoffWatson_sameSign {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) :
    doubleGeometricProfile (cutoffWatsonSchwartz hφ hl hD hcut) 1 1 x =
      cutoffSameSignWatsonProfile φ D x := by
  let A := Real.log (l ^ 2 / (4 * (U + 2 * D + 1)))
  let C := Real.log (U + 2 * D + 1)
  let χ := logWindow A C
  have hc : Continuous χ := (logWindow_contDiff A C).continuous
  have hs : ∀ r, χ r ≠ 0 → -(logWindowRadius A C + 1) ≤ r ∧ r ≤ logWindowRadius A C + 1 :=
    fun _ hr ↦ logWindow_support hr
  have hχone : ∀ u v, (cutoffWatsonSchwartz hφ hl hD hcut) !₂[u, v] ≠ 0 → χ u = 1 := by
    intro u v huv
    obtain ⟨ha, hb, _, _⟩ := cutoffWatsonLogKernel_support hl hD hcut huv
    exact logWindow_eq_one ha hb
  have hψone : ∀ u v, (cutoffWatsonSchwartz hφ hl hD hcut) !₂[u, v] ≠ 0 → χ v = 1 := by
    intro u v huv
    obtain ⟨_, _, ha, hb⟩ := cutoffWatsonLogKernel_support hl hD hcut huv
    exact logWindow_eq_one ha hb
  rw [doubleGeometricProfile_eq_swapped_positive _ hc hc hs hs hχone hψone _ _ hx]
  simp_rw [integral_doubleGeometricKernel_cutoffWatson_sameSign hφ hl hD hcut hx]
  rfl

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/SameSignVolterraCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set
open scoped Topology


theorem hasDerivAt_geometricWatsonP (x s : ℝ) :
    HasDerivAt (geometricWatsonP x) (-x * s / (Real.sqrt (1 + s ^ 2)) ^ 3) s := by
  have hroot : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + r ^ 2))
      (2 * s / (2 * Real.sqrt (1 + s ^ 2))) s := by
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (((hasDerivAt_id s).pow 2).const_add 1).sqrt (by positivity : 1 + s ^ 2 ≠ 0)
  have hr : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  convert (hasDerivAt_const s x).div hroot hr using 1
  · funext r
    rfl
  · field_simp
    <;> ring

theorem geometricWatsonP_injOn {x : ℝ} (hx : 0 < x) :
    InjOn (geometricWatsonP x) (Ioi 0) := by
  intro a ha b hb he
  change 0 < a at ha
  change 0 < b at hb
  have hra : Real.sqrt (1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrb : Real.sqrt (1 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have he' := (div_eq_div_iff hra hrb).mp he
  have hroot := mul_left_cancel₀ hx.ne' he'
  have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hroot
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  exact (sq_eq_sq₀ ha.le hb.le).mp (by linarith only [hsq])

theorem geometricWatsonP_image {x : ℝ} (hx : 0 < x) :
    geometricWatsonP x '' Ioi 0 = Ioo 0 x := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    change 0 < s at hs
    refine ⟨geometricWatsonP_pos hx s, ?_⟩
    have hr : 1 < Real.sqrt (1 + s ^ 2) := by
      apply (Real.lt_sqrt zero_le_one).mpr
      nlinarith only [sq_pos_of_pos hs]
    exact div_lt_self hx hr
  · intro hp
    let s := Real.sqrt ((x / p) ^ 2 - 1)
    have hratio : 1 < x / p := (one_lt_div hp.1).mpr hp.2
    have harg : 0 < (x / p) ^ 2 - 1 := by nlinarith only [hratio]
    have hs : 0 < s := Real.sqrt_pos.mpr harg
    have hs2 : s ^ 2 = (x / p) ^ 2 - 1 := Real.sq_sqrt harg.le
    have hroot : Real.sqrt (1 + s ^ 2) = x / p := by
      rw [show 1 + s ^ 2 = (x / p) ^ 2 by linarith only [hs2]]
      exact Real.sqrt_sq (div_pos hx hp.1).le
    refine ⟨s, hs, ?_⟩
    unfold geometricWatsonP
    rw [hroot]
    field_simp

theorem geometricWatsonP_tail_argument (x s : ℝ) :
    (geometricWatsonP x s) ^ 2 * s ^ 2 = x ^ 2 - (geometricWatsonP x s) ^ 2 := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)
  unfold geometricWatsonP
  field_simp
  nlinarith only [hsq]

theorem integral_geometricWatsonP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {x : ℝ} (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), ((geometricWatsonP x s) ^ 2 * s / Real.sqrt (1 + s ^ 2)) •
      f (geometricWatsonP x s)) = x • ∫ p in Ioo (0 : ℝ) x, f p := by
  have hchange : (∫ s in Ioi (0 : ℝ), (x * s / (Real.sqrt (1 + s ^ 2)) ^ 3) •
      f (geometricWatsonP x s)) = ∫ p in Ioo (0 : ℝ) x, f p := by
    have hi := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ (hasDerivAt_geometricWatsonP x s).hasDerivWithinAt)
      (geometricWatsonP_injOn hx) f
    rw [geometricWatsonP_image hx] at hi
    symm
    convert hi using 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    dsimp only
    congr 1
    have hp : 0 < x * s / (Real.sqrt (1 + s ^ 2)) ^ 3 := by positivity
    have hneg : -x * s / (Real.sqrt (1 + s ^ 2)) ^ 3 < 0 := by
      calc
        _ = -(x * s / (Real.sqrt (1 + s ^ 2)) ^ 3) := by ring
        _ < 0 := neg_lt_zero.mpr hp
    rw [abs_of_neg hneg]
    ring
  rw [← hchange, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  rw [smul_smul]
  congr 1
  unfold geometricWatsonP
  field_simp
  <;> ring

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/KuznetsovRadial/SameSignNeumannPairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 900000 in
lemma conj_nAtiveJNat_zero_real (x : ℝ) : conj (nAtiveJNat 0 x) = nAtiveJNat 0 x := by
  rw [nAtiveJNat_zero_real_integral]
  exact Complex.conj_ofReal _

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/LogTanhFourier/Series.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform Real
open scoped Topology ENNReal FourierTransform


set_option maxHeartbeats 700000 in
def logTanhFourierTerm (w : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  Real.fourierChar (-(x * w)) • (logTanhTerm n x : ℂ)

set_option maxHeartbeats 700000 in
lemma norm_logTanhFourierTerm (w : ℝ) (n : ℕ) (x : ℝ) :
    ‖logTanhFourierTerm w n x‖ = logTanhTerm n x := by
  simp only [logTanhFourierTerm, Circle.norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (logTanhTerm_nonneg n x)]

set_option maxHeartbeats 700000 in
lemma integrable_logTanhFourierTerm (w : ℝ) (n : ℕ) :
    Integrable (logTanhFourierTerm w n) := by
  refine (integrable_norm_iff ?_).mp ?_
  · unfold logTanhFourierTerm logTanhTerm
    fun_prop
  · simpa only [norm_logTanhFourierTerm] using integrable_logTanhTerm n

set_option maxHeartbeats 700000 in
lemma integral_logTanhFourierTerm (w : ℝ) (n : ℕ) :
    (∫ x : ℝ, logTanhFourierTerm w n x) = (4 * oddResolvent (2 * Real.pi * w) n : ℝ) := by
  have ha : 0 < 2 * (n : ℝ) + 1 := by positivity
  calc
    _ = ((2 / (2 * (n : ℝ) + 1) : ℝ) : ℂ) *
        𝓕 (fun x : ℝ => (Real.exp (-(2 * (n : ℝ) + 1) * |x|) : ℂ)) w := by
      rw [fourier_real_eq, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [logTanhFourierTerm, logTanhTerm, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]
      ring
    _ = _ := by
      rw [fourier_exp_neg_abs ha]
      unfold oddResolvent
      have hane : (2 * (n : ℝ) + 1 : ℝ) ≠ 0 := ha.ne'
      have hden : (2 * (n : ℝ) + 1) ^ 2 + (2 * Real.pi * w) ^ 2 ≠ 0 := by positivity
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
      <;> ring

set_option maxHeartbeats 700000 in
lemma fourier_logTanhKernel_eq_tsum (w : ℝ) :
    𝓕 (fun x : ℝ => (logTanhKernel x : ℂ)) w =
      -((4 * ∑' n : ℕ, oddResolvent (2 * Real.pi * w) n : ℝ) : ℂ) := by
  have hs : Summable (fun n : ℕ => ∫ x : ℝ, ‖logTanhFourierTerm w n x‖) := by
    simpa only [norm_logTanhFourierTerm] using summable_integral_logTanhTerm
  have hi := hasSum_integral_of_summable_integral_norm (integrable_logTanhFourierTerm w) hs
  have hae : (fun x : ℝ => ∑' n : ℕ, logTanhFourierTerm w n x) =ᵐ[volume]
      fun x => -(Real.fourierChar (-(x * w)) • (logTanhKernel x : ℂ)) := by
    filter_upwards [ae_hasSum_logTanhTerm] with x hx
    have hcx := (Complex.ofRealCLM.hasSum hx).mul_left (Real.fourierChar (-(x * w)) : ℂ)
    simpa only [logTanhFourierTerm, Circle.smul_def, Complex.ofRealCLM_apply,
      Complex.ofReal_neg, mul_neg, smul_eq_mul] using hcx.tsum_eq
  rw [integral_congr_ae hae, integral_neg, ← fourier_real_eq] at hi
  simp_rw [integral_logTanhFourierTerm] at hi
  have heq : (∑' n : ℕ, ((4 * oddResolvent (2 * Real.pi * w) n : ℝ) : ℂ)) =
      ((4 * ∑' n : ℕ, oddResolvent (2 * Real.pi * w) n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_tsum, tsum_mul_left]
  have h := hi.tsum_eq.symm
  rw [heq] at h
  exact neg_eq_iff_eq_neg.mp h

end
end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/LogTanhFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory FourierTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 700000 in
theorem fourier_logTanhKernel {w : ℝ} (hw : w ≠ 0) :
    𝓕 (fun x : ℝ => (logTanhKernel x : ℂ)) w =
      ((-Real.tanh (Real.pi ^ 2 * w) / (2 * w) : ℝ) : ℂ) := by
  have ha : 2 * Real.pi * w ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hw
  rw [fourier_logTanhKernel_eq_tsum, tsum_oddResolvent ha,
    show Real.pi * (2 * Real.pi * w) / 2 = Real.pi ^ 2 * w by ring]
  exact_mod_cast (show -(4 * (Real.pi * Real.tanh (Real.pi ^ 2 * w) / (4 * (2 * Real.pi * w)))) =
      -Real.tanh (Real.pi ^ 2 * w) / (2 * w) by
    field_simp
    <;> ring)

end
end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSearsEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 800000 in
lemma sameSignKernel_neg (t : ℂ) (x : ℝ) : sameSignKernel (-t) x = sameSignKernel t x := by
  by_cases ht : t = 0
  · simp [ht]
  · simp only [sameSignKernel, neg_eq_zero, ht, ite_false, mul_neg, neg_mul,
      neg_neg, Complex.sinh_neg, div_neg]
    ring

set_option maxHeartbeats 800000 in
lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  have hh : |Real.sinh u| ≤ Real.cosh u := by
    nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u, abs_nonneg (Real.sinh u), sq_abs (Real.sinh u)]
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _)]
  exact (div_le_one (Real.cosh_pos _)).mpr hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignScaledAbel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 800000 in
def positiveScaleEquiv (a : ℝ) (ha : 0 < a) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 a ha.ne')

set_option maxHeartbeats 800000 in
lemma positiveScaleEquiv_apply (a : ℝ) (ha : 0 < a) (x : ℝ) : positiveScaleEquiv a ha x = a * x := rfl

set_option maxHeartbeats 800000 in
def dilatedSchwartzDerivative (F : SchwartzMap ℝ ℂ) (a : ℝ) (ha : 0 < a) : SchwartzMap ℝ ℂ :=
  (a : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (positiveScaleEquiv a ha) F

set_option maxHeartbeats 800000 in
lemma dilatedSchwartzDerivative_apply (F : SchwartzMap ℝ ℂ) (a : ℝ) (ha : 0 < a) (x : ℝ) :
    dilatedSchwartzDerivative F a ha x = (a : ℂ) * F (a * x) := rfl

set_option maxHeartbeats 800000 in
lemma sqrt_scaled_square_difference {a q s : ℝ} (ha : 0 < a) :
    Real.sqrt ((a * s) ^ 2 - (a * q) ^ 2) = a * Real.sqrt (s ^ 2 - q ^ 2) := by
  rw [show (a * s) ^ 2 - (a * q) ^ 2 = a ^ 2 * (s ^ 2 - q ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

set_option maxHeartbeats 800000 in
lemma schwartzAbelKernel_dilated (F : SchwartzMap ℝ ℂ) {a q s : ℝ} (ha : 0 < a)
    (hq : 0 < q) (hs : q < s) :
    schwartzAbelKernel (dilatedSchwartzDerivative F a ha) q s =
      ((a ^ 2 : ℝ) : ℂ) * schwartzAbelKernel F (a * q) (a * s) := by
  rw [schwartzAbelKernel, dilatedSchwartzDerivative_apply, schwartzAbelKernel,
    sqrt_scaled_square_difference ha]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hrC : ((Real.sqrt (s ^ 2 - q ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abelSquareRadius_pos hq hs).ne'
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
theorem integral_schwartzAbelKernel_dilated (F : SchwartzMap ℝ ℂ) {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) :
    (∫ s : ℝ in Ioi q, schwartzAbelKernel (dilatedSchwartzDerivative F a ha) q s) =
      (a : ℂ) * ∫ s : ℝ in Ioi (a * q), schwartzAbelKernel F (a * q) s := by
  calc
    _ = ((a ^ 2 : ℝ) : ℂ) * ∫ s : ℝ in Ioi q, schwartzAbelKernel F (a * q) (a * s) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      exact schwartzAbelKernel_dilated F ha hq hs
    _ = _ := by
      rw [integral_comp_mul_left_Ioi _ q ha, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      field_simp

set_option maxHeartbeats 800000 in
def dilatedPhysical {Y : ℝ} (g : LogTest Y) (a x : ℝ) : ℂ := g.physical (x / a)

set_option maxHeartbeats 800000 in
def dilatedHankelSource {Y : ℝ} (g : LogTest Y) (a q : ℝ) : ℂ :=
  (a : ℂ) * hankelSourceTransform g (a * q)

set_option maxHeartbeats 800000 in
def dilatedCosineSource {Y : ℝ} (g : LogTest Y) (a q : ℝ) : ℂ :=
  physicalCosineSource g (a * q)

set_option maxHeartbeats 800000 in
theorem hasDerivAt_dilatedCosineSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a q : ℝ) :
    HasDerivAt (dilatedCosineSource g a)
      (a • deriv (physicalCosineSource g) (a * q)) q := by
  have hd : HasDerivAt (fun r : ℝ => a * r) a q := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id q).const_mul a
  exact (((physicalCosineSource_contDiff g hY).differentiable (by simp) (a * q)).hasDerivAt).scomp q hd

set_option maxHeartbeats 800000 in
theorem dilatedHankelSource_abel_inverse {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a q : ℝ} (ha : 1 ≤ a) (hq : 1 < q) :
    dilatedHankelSource g a q = -(2 / Real.pi : ℂ) * ∫ s : ℝ in Ioi q,
      schwartzAbelKernel (dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz g hY) a
        (lt_of_lt_of_le zero_lt_one ha)) q s := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have haq : 1 < a * q := by nlinarith
  rw [integral_schwartzAbelKernel_dilated _ ha0 (zero_lt_one.trans hq), dilatedHankelSource,
    hankelSourceTransform_abelKernel g hY haq]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignScaledRadial.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 800000 in
theorem radialSchwartz_fourier_norm (F : SchwartzMap ℂ ℂ)
    (hF : ∀ z : ℂ, F z = F (‖z‖ : ℝ)) (ξ : ℂ) :
    (𝓕 F : SchwartzMap ℂ ℂ) ξ = (𝓕 F : SchwartzMap ℂ ℂ) (‖ξ‖ : ℝ) := by
  by_cases hξ : ξ = 0
  · simp only [hξ, norm_zero, Complex.ofReal_zero]
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  let c : Circle := ⟨ξ / (‖ξ‖ : ℂ), by
    simp [Submonoid.unitSphere, norm_div, Complex.norm_of_nonneg (norm_nonneg ξ), hnorm]⟩
  let A : ℂ ≃ₗᵢ[ℝ] ℂ := rotation c
  have hA : A (‖ξ‖ : ℂ) = ξ := by
    change (ξ / (‖ξ‖ : ℂ)) * (‖ξ‖ : ℂ) = ξ
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm)
  have he : (F : ℂ → ℂ) ∘ A = (F : ℂ → ℂ) := by
    funext z
    dsimp only [Function.comp_apply]
    rw [hF (A z), A.norm_map, ← hF z]
  have hh := Real.fourier_comp_linearIsometry A (F : ℂ → ℂ) (‖ξ‖ : ℂ)
  rw [he, hA] at hh
  exact hh.symm

set_option maxHeartbeats 800000 in
def complexPositiveScaleEquiv (a : ℝ) (ha : 0 < a) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ) (Units.mk0 a ha.ne')

set_option maxHeartbeats 800000 in
def dilatedRadialSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a) : SchwartzMap ℂ ℂ :=
  (a : ℂ)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (complexPositiveScaleEquiv a⁻¹ (inv_pos.mpr ha)) (radialHankelSchwartz g hY)

set_option maxHeartbeats 800000 in
lemma dilatedRadialSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a) (z : ℂ) :
    dilatedRadialSchwartz g hY a ha z = dilatedPhysical g a ‖z‖ / (‖z‖ : ℂ) := by
  change (a : ℂ)⁻¹ * radialHankelSchwartz g hY (a⁻¹ • z) = _
  rw [radialHankelSchwartz_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  by_cases hz : ‖z‖ = 0
  · simp only [hz, mul_zero, Complex.ofReal_zero, div_zero, mul_zero]
  · have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    simp only [dilatedPhysical, ← div_eq_inv_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp

set_option maxHeartbeats 800000 in
lemma dilatedRadialSchwartz_real {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a)
    {r : ℝ} (hr : 0 ≤ r) :
    dilatedRadialSchwartz g hY a ha r = dilatedPhysical g a r / (r : ℂ) := by
  rw [dilatedRadialSchwartz_apply, Complex.norm_of_nonneg hr]

set_option maxHeartbeats 800000 in
lemma dilatedRadialSchwartz_norm {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a) (z : ℂ) :
    dilatedRadialSchwartz g hY a ha z = dilatedRadialSchwartz g hY a ha (‖z‖ : ℝ) := by
  rw [dilatedRadialSchwartz_real g hY a ha (norm_nonneg z), dilatedRadialSchwartz_apply]

set_option maxHeartbeats 800000 in
theorem dilatedHankelSource_eq_integral {Y : ℝ} (g : LogTest Y) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    dilatedHankelSource g a q =
      ∫ r : ℝ in Ioi 0, nAtiveJNat 0 ((q * r : ℝ) : ℂ) * dilatedPhysical g a r := by
  have hh := integral_comp_mul_left_Ioi' (fun r : ℝ =>
    nAtiveJNat 0 ((q * r : ℝ) : ℂ) * dilatedPhysical g a r) 0 ha
  rw [mul_zero] at hh
  rw [← hh, dilatedHankelSource, hankelSourceTransform, Complex.real_smul]
  refine congrArg (HMul.hMul _) ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only [dilatedPhysical]
  rw [mul_div_cancel_left₀ r ha.ne']
  congr 2
  push_cast
  ring

set_option maxHeartbeats 800000 in
theorem dilatedRadialSchwartz_fourier_real {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    (𝓕 (dilatedRadialSchwartz g hY a ha) : SchwartzMap ℂ ℂ) ξ =
      (2 * Real.pi : ℂ) * dilatedHankelSource g a (2 * Real.pi * ξ) := by
  rw [radialSchwartz_fourier_real _ (dilatedRadialSchwartz_norm g hY a ha),
    dilatedHankelSource_eq_integral g ha]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [dilatedRadialSchwartz_real g hY a ha hr.le]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignScaledHankelPairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 800000 in
lemma continuous_dilatedPhysical {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) :
    Continuous (dilatedPhysical g a) :=
  (logTest_physical_contDiff g hY).continuous.comp (continuous_id.div_const a)

set_option maxHeartbeats 800000 in
theorem integrable_dilatedPhysical {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {a : ℝ} (ha : 0 < a) :
    Integrable (dilatedPhysical g a) := by
  have hi := ((logTest_physical_contDiff g hY).continuous.integrable_of_hasCompactSupport
    (logTest_physical_hasCompactSupport g hY)).comp_mul_left' (inv_ne_zero ha.ne')
  change Integrable (fun x : ℝ => g.physical (x / a))
  simpa only [div_eq_mul_inv, mul_comm] using hi

set_option maxHeartbeats 800000 in
def dilatedHankelEnergyIntegrand {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a r : ℝ) : ℂ :=
  (r : ℂ) * (hankelSourceTransform g r * conj (dilatedHankelSource h a r))

set_option maxHeartbeats 800000 in
lemma dilatedHankelEnergy_fourier_weight {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (r : ℂ) * ((𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) r *
      conj ((𝓕 (dilatedRadialSchwartz h hZ a ha) : SchwartzMap ℂ ℂ) r)) =
      (2 * Real.pi : ℂ) * dilatedHankelEnergyIntegrand g h a (2 * Real.pi * r) := by
  rw [radialHankelSchwartz_fourier_real, dilatedRadialSchwartz_fourier_real h hZ ha]
  simp only [dilatedHankelEnergyIntegrand, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

set_option maxHeartbeats 800000 in
theorem integrable_dilatedHankelEnergyIntegrand {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) : Integrable (dilatedHankelEnergyIntegrand g h a) := by
  let F := 𝓕 (radialHankelSchwartz g hY)
  let G := 𝓕 (dilatedRadialSchwartz h hZ a ha)
  have hi := (integrable_realAxisSchwartz_mul (schwartzProductConj F G)).const_mul ((2 * Real.pi : ℂ)⁻¹)
  have he : (fun r : ℝ => (2 * Real.pi : ℂ)⁻¹ * ((r : ℂ) * schwartzProductConj F G r)) =
      fun r : ℝ => dilatedHankelEnergyIntegrand g h a (2 * Real.pi * r) := by
    funext r
    rw [schwartzProductConj_apply, dilatedHankelEnergy_fourier_weight g h hY hZ ha]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)), one_mul]
  rw [he] at hi
  exact (integrable_comp_mul_left_iff (dilatedHankelEnergyIntegrand g h a)
    (by positivity : 2 * Real.pi ≠ 0)).mp hi

set_option maxHeartbeats 800000 in
theorem hankelSourceTransform_dilated_parseval {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) :
    (∫ r : ℝ in Ioi 0, g.physical r * conj (dilatedPhysical h a r) / (r : ℂ)) =
      ∫ r : ℝ in Ioi 0, dilatedHankelEnergyIntegrand g h a r := by
  have hh := radialSchwartzPair_plancherel (radialHankelSchwartz g hY) (dilatedRadialSchwartz h hZ a ha)
    (fun z => (radialHankelSchwartz_norm g hY z).symm) (dilatedRadialSchwartz_norm h hZ a ha)
    (radialHankelSchwartz_fourier_norm g hY)
    (radialSchwartz_fourier_norm _ (dilatedRadialSchwartz_norm h hZ a ha))
  have hs : (∫ r : ℝ in Ioi 0, (r : ℂ) *
      (radialHankelSchwartz g hY r * conj (dilatedRadialSchwartz h hZ a ha r))) =
      ∫ r : ℝ in Ioi 0, g.physical r * conj (dilatedPhysical h a r) / (r : ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [radialHankelSchwartz_real g hY hr.le, dilatedRadialSchwartz_real h hZ a ha hr.le,
      map_div₀, Complex.conj_ofReal]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
  rw [hs] at hh
  rw [hh]
  simp_rw [dilatedHankelEnergy_fourier_weight g h hY hZ ha]
  rw [integral_const_mul, integral_comp_mul_left_Ioi _ 0 (by positivity : 0 < 2 * Real.pi),
    mul_zero, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mul_inv_cancel₀ (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)), one_mul]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignScaledBoundary.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 800000 in
lemma sameSignTransform_eq_physicalKernel (f : ℝ → ℂ) (t : ℂ) :
    sameSignTransform f t = ∫ x : ℝ in Ioi 0, sameSignKernel t x * (f x / (x : ℂ)) := by
  by_cases ht : t = 0
  · simp only [sameSignTransform, sameSignKernel, ht, ite_true]
  · simp only [sameSignTransform, sameSignKernel, ht, ite_false]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by dsimp only; ring)

set_option maxHeartbeats 800000 in
theorem sameSignTransform_dilated_logIntegral {Y : ℝ} (g : LogTest Y) {a : ℝ} (ha : 0 < a) (t : ℂ) :
    sameSignTransform (dilatedPhysical g a) t =
      ∫ u : ℝ, sameSignKernel t (a * Real.exp u) * g.profile u := by
  rw [sameSignTransform_eq_physicalKernel]
  have hh := integral_comp_mul_left_Ioi' (fun x : ℝ => sameSignKernel t x *
    (dilatedPhysical g a x / (x : ℂ))) 0 ha
  rw [mul_zero] at hh
  rw [← hh, ← integral_smul]
  trans ∫ y : ℝ in Ioi 0, sameSignKernel t (a * y) * (g.physical y / (y : ℂ))
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only [dilatedPhysical]
    rw [mul_div_cancel_left₀ y ha.ne', Complex.real_smul, Complex.ofReal_mul]
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp
  · rw [← integral_comp_exp]
    apply integral_congr_ae
    exact Eventually.of_forall (fun u => by
      dsimp only
      rw [LogTest.physical, ite_eq_left (Real.exp_pos u), Real.log_exp, Complex.real_smul]
      have hu : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
      field_simp)

set_option maxHeartbeats 800000 in
def dilatedKBoundaryKernel (ν : ℂ) (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  nAtiveKBoundaryKernel ν (p.1, p.2 + Real.log a)

set_option maxHeartbeats 800000 in
lemma continuous_dilatedKBoundaryKernel (ν : ℂ) (a : ℝ) : Continuous (dilatedKBoundaryKernel ν a) :=
  (continuous_nAtiveKBoundaryKernel ν).comp (by fun_prop)

set_option maxHeartbeats 800000 in
def nAtiveDilatedKAbelAverage {Y : ℝ} (g : LogTest Y) (a : ℝ) (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, dilatedKBoundaryKernel ν a (ε, u) * g.profile u

set_option maxHeartbeats 800000 in
lemma integrable_nAtiveDilatedKAbelAverage {Y : ℝ} (g : LogTest Y) (a : ℝ) (ν : ℂ) (ε : ℝ) :
    Integrable (fun u : ℝ => dilatedKBoundaryKernel ν a (ε, u) * g.profile u) := by
  have hc : Continuous (fun u : ℝ => dilatedKBoundaryKernel ν a (ε, u) * g.profile u) :=
    ((continuous_dilatedKBoundaryKernel ν a).comp (continuous_const.prodMk continuous_id)).mul g.smooth.continuous
  exact hc.integrable_of_hasCompactSupport g.compact.mul_left

set_option maxHeartbeats 800000 in
theorem continuousAt_nAtiveDilatedKAbelAverage_zero {Y : ℝ} (g : LogTest Y) (a : ℝ) (ν : ℂ) :
    ContinuousAt (nAtiveDilatedKAbelAverage g a ν) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod g.compact).exists_bound_of_continuousOn
    (continuous_dilatedKBoundaryKernel ν a).continuousOn
  unfold nAtiveDilatedKAbelAverage
  apply continuousAt_of_dominated (bound := fun u : ℝ => C * ‖g.profile u‖)
  · exact Eventually.of_forall (fun ε => (integrable_nAtiveDilatedKAbelAverage g a ν ε).aestronglyMeasurable)
  · filter_upwards [show ∀ᶠ ε : ℝ in 𝓝 0, ε ∈ Icc (-1 : ℝ) 1 from Icc_mem_nhds (by norm_num) (by norm_num)] with ε hε
    exact Eventually.of_forall (fun u => by
      by_cases hu : g.profile u = 0
      · simp only [hu, mul_zero, norm_zero, le_refl]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC (ε, u) ⟨hε, subset_tsupport _ hu⟩) (norm_nonneg _))
  · exact g.integrable.norm.const_mul C
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun ε : ℝ => dilatedKBoundaryKernel ν a (ε, u) * g.profile u) :=
        ((continuous_dilatedKBoundaryKernel ν a).comp (continuous_id.prodMk continuous_const)).mul continuous_const
      exact hc.continuousAt)

set_option maxHeartbeats 800000 in
lemma nAtiveDilatedKAbelAverage_zero {Y : ℝ} (g : LogTest Y) {a : ℝ} (ha : 0 < a) {t : ℂ}
    (ht : t ≠ 0) (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    nAtiveDilatedKAbelAverage g a (2 * Complex.I * t) 0 = -sameSignTransform (dilatedPhysical g a) t := by
  rw [nAtiveDilatedKAbelAverage, sameSignTransform_dilated_logIntegral g ha, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedKBoundaryKernel, nAtiveKBoundaryKernel]
    simp only [Complex.ofReal_zero, zero_add, zero_sub]
    rw [nAtiveKContinuation_rotated_sum_sameSign ht hs (Real.exp_pos (u + Real.log a)),
      Real.exp_add, Real.exp_log ha, mul_comm (Real.exp u) a]
    ring)

set_option maxHeartbeats 800000 in
def complexDilatedKAbelAverage {Y : ℝ} (g : LogTest Y) (a : ℝ) (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, (complexKIntegral ν (((ε : ℂ) + Complex.I) * (Real.exp (u + Real.log a) : ℂ)) +
    complexKIntegral ν (((ε : ℂ) - Complex.I) * (Real.exp (u + Real.log a) : ℂ))) * g.profile u

set_option maxHeartbeats 800000 in
theorem complexDilatedKAbelAverage_eq_nAtive {Y : ℝ} (g : LogTest Y) (a : ℝ) {ν : ℂ}
    (hν : ν ∈ BesselConnection.orderStrip) (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    complexDilatedKAbelAverage g a ν ε = nAtiveDilatedKAbelAverage g a ν ε := by
  unfold complexDilatedKAbelAverage nAtiveDilatedKAbelAverage
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedKBoundaryKernel, nAtiveKBoundaryKernel]
    have hp : 0 < (((ε : ℂ) + Complex.I) * (Real.exp (u + Real.log a) : ℂ)).re := by
      simpa only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
        Complex.ofReal_im, Complex.add_im, Complex.I_im, zero_add, mul_zero, sub_zero] using
        mul_pos hε (Real.exp_pos _)
    have hm : 0 < (((ε : ℂ) - Complex.I) * (Real.exp (u + Real.log a) : ℂ)).re := by
      simpa only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
        Complex.ofReal_im, Complex.sub_im, Complex.I_im, zero_sub, mul_zero, sub_zero] using
        mul_pos hε (Real.exp_pos _)
    rw [complexKIntegral_eq_nAtiveKContinuation hν hs hp, complexKIntegral_eq_nAtiveKContinuation hν hs hm])

set_option maxHeartbeats 800000 in
theorem complexDilatedKAbelAverage_tendsto {Y : ℝ} (g : LogTest Y) {a : ℝ} (ha : 0 < a) {t : ℂ}
    (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    Tendsto (complexDilatedKAbelAverage g a (2 * Complex.I * t)) (𝓝[>] (0 : ℝ))
      (𝓝 (-sameSignTransform (dilatedPhysical g a) t)) := by
  have hh := (continuousAt_nAtiveDilatedKAbelAverage_zero g a (2 * Complex.I * t)).tendsto
  rw [nAtiveDilatedKAbelAverage_zero g ha ht hs] at hh
  apply (hh.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (complexDilatedKAbelAverage_eq_nAtive g a hν hs hε).symm

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignScaledKSource.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 800000 in
def dilatedKSourceJoint {Y : ℝ} (g : LogTest Y) (a : ℝ) (ν : ℂ) (ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  (complexKIntegrand ν (((ε : ℂ) + Complex.I) * (Real.exp (p.2 + Real.log a) : ℂ)) p.1 +
    complexKIntegrand ν (((ε : ℂ) - Complex.I) * (Real.exp (p.2 + Real.log a) : ℂ)) p.1) * g.profile p.2

set_option maxHeartbeats 800000 in
lemma norm_dilatedKSourceJoint_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {a : ℝ} (ha : 0 < a)
    (ν : ℂ) {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    ‖dilatedKSourceJoint g a ν ε p‖ ≤
      (2 * SpectralKernel.integrand ν.re (ε * (a * (Real.exp (-10) / Y))) p.1) * ‖g.profile p.2‖ := by
  by_cases hu : g.profile p.2 = 0
  · simp only [dilatedKSourceJoint, hu, mul_zero, norm_zero, le_refl]
  have hl : Real.exp (-10) / Y ≤ Real.exp p.2 :=
    (div_le_iff₀ hY).mpr (by simpa only [mul_comm] using (g.window p.2 hu).1)
  have hl' : a * (Real.exp (-10) / Y) ≤ Real.exp (p.2 + Real.log a) := by
    rw [Real.exp_add, Real.exp_log ha, mul_comm (Real.exp p.2) a]
    exact mul_le_mul_of_nonneg_left hl ha.le
  have hheight : SpectralKernel.integrand ν.re (ε * Real.exp (p.2 + Real.log a)) p.1 ≤
      SpectralKernel.integrand ν.re (ε * (a * (Real.exp (-10) / Y))) p.1 := by
    unfold SpectralKernel.integrand
    apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hl' hε.le)) (Real.cosh_pos _).le
  have hp := norm_shiftedComplexKIntegrand_le ν ε 1 (Real.exp (p.2 + Real.log a)) p.1
  have hm := norm_shiftedComplexKIntegrand_le ν ε (-1) (Real.exp (p.2 + Real.log a)) p.1
  simp only [Complex.ofReal_one, one_mul] at hp
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hm
  rw [dilatedKSourceJoint, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((norm_add_le _ _).trans ((add_le_add (hp.trans hheight) (hm.trans hheight)).trans_eq (by ring))) (norm_nonneg _)

set_option maxHeartbeats 800000 in
theorem integrable_dilatedKSourceJoint {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {a : ℝ} (ha : 0 < a)
    (ν : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (dilatedKSourceJoint g a ν ε) ((volume.restrict (Ici (0 : ℝ))).prod volume) := by
  have hl : 0 < ε * (a * (Real.exp (-10) / Y)) := by positivity
  have hc : Continuous (dilatedKSourceJoint g a ν ε) := by
    unfold dilatedKSourceJoint complexKIntegrand
    have hg := g.smooth.continuous
    fun_prop
  exact (((SpectralKernel.integrable_integrand ν.re hl).const_mul 2).mul_prod g.integrable.norm).mono'
    hc.aestronglyMeasurable (Eventually.of_forall (norm_dilatedKSourceJoint_le g hY ha ν hε))

set_option maxHeartbeats 800000 in
lemma dilatedKSourceJoint_integral_v {Y : ℝ} (g : LogTest Y) (a : ℝ) (ν : ℂ)
    {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    (∫ v : ℝ in Ici 0, dilatedKSourceJoint g a ν ε (v, u)) =
      (complexKIntegral ν (((ε : ℂ) + Complex.I) * (Real.exp (u + Real.log a) : ℂ)) +
        complexKIntegral ν (((ε : ℂ) - Complex.I) * (Real.exp (u + Real.log a) : ℂ))) * g.profile u := by
  have hp : 0 < (((ε : ℂ) + Complex.I) * (Real.exp (u + Real.log a) : ℂ)).re := by
    simpa only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.ofReal_im, Complex.add_im, Complex.I_im, zero_add, mul_zero, sub_zero] using
      mul_pos hε (Real.exp_pos (u + Real.log a))
  have hm : 0 < (((ε : ℂ) - Complex.I) * (Real.exp (u + Real.log a) : ℂ)).re := by
    simpa only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
      Complex.ofReal_im, Complex.sub_im, Complex.I_im, zero_sub, mul_zero, sub_zero] using
      mul_pos hε (Real.exp_pos (u + Real.log a))
  simp only [dilatedKSourceJoint, Prod.fst, Prod.snd]
  rw [integral_mul_const, integral_add (integrable_complexKIntegrand ν hp) (integrable_complexKIntegrand ν hm)]
  rfl

set_option maxHeartbeats 800000 in
lemma dilatedKSourceJoint_integral_u {Y : ℝ} (g : LogTest Y) {a : ℝ} (ha : 0 < a) (ν : ℂ) (ε v : ℝ) :
    (∫ u : ℝ, dilatedKSourceJoint g a ν ε (v, u)) =
      2 * Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (a * Real.cosh v) := by
  rw [physicalDampedCosine_logIntegral, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedKSourceJoint, complexKIntegrand]
    rw [Real.exp_add, Real.exp_log ha]
    have hh := dampedCosine_exp_pair ε (a * Real.cosh v * Real.exp u)
    simp only [Complex.ofReal_mul] at hh
    have hp : -(((ε : ℂ) + Complex.I) * ((Real.exp u * a : ℝ) : ℂ)) * (Real.cosh v : ℂ) =
      -((ε : ℂ) + Complex.I) * (((a * Real.cosh v * Real.exp u : ℝ) : ℂ)) := by push_cast; ring
    have hm : -(((ε : ℂ) - Complex.I) * ((Real.exp u * a : ℝ) : ℂ)) * (Real.cosh v : ℂ) =
      -((ε : ℂ) - Complex.I) * (((a * Real.cosh v * Real.exp u : ℝ) : ℂ)) := by push_cast; ring
    rw [hp, hm]
    simp only [Complex.ofReal_mul,
      show -ε * (a * Real.cosh v * Real.exp u) = -ε * (a * Real.cosh v) * Real.exp u by ring] at hh ⊢
    linear_combination (2 * Complex.cosh (ν * (v : ℂ)) * g.profile u) * hh)

set_option maxHeartbeats 800000 in
theorem complexDilatedKAbelAverage_eq_orderCosine {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 0 < a) (ν : ℂ) {ε : ℝ} (hε : 0 < ε) :
    complexDilatedKAbelAverage g a ν ε = 2 * ∫ v : ℝ in Ici 0,
      Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (a * Real.cosh v) := by
  unfold complexDilatedKAbelAverage
  calc
    _ = ∫ u : ℝ, ∫ v : ℝ in Ici 0, dilatedKSourceJoint g a ν ε (v, u) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => (dilatedKSourceJoint_integral_v g a ν hε u).symm)
    _ = ∫ v : ℝ in Ici 0, ∫ u : ℝ, dilatedKSourceJoint g a ν ε (v, u) :=
      (integral_integral_swap (f := fun v u : ℝ => dilatedKSourceJoint g a ν ε (v, u))
        (integrable_dilatedKSourceJoint g hY ha ν hε)).symm
    _ = _ := by
      simp_rw [dilatedKSourceJoint_integral_u g ha]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall (fun v => by dsimp only; ring))

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignScaledOrderCosine.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 800000 in
lemma continuous_physicalDampedCosine_scaled_cosh {Y : ℝ} (g : LogTest Y) {a ε : ℝ}
    (ha : 0 < a) (hε : 0 ≤ ε) :
    Continuous (fun v : ℝ => physicalDampedCosine g ε (a * Real.cosh v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  simp_rw [physicalDampedCosine_logIntegral]
  apply continuousAt_of_dominated (bound := fun u : ℝ => ‖g.profile u‖)
  · exact Eventually.of_forall (fun w => by
      have hg := g.smooth.continuous
      exact (by fun_prop : Continuous (fun u : ℝ =>
        ((Real.exp (-ε * (a * Real.cosh w * Real.exp u)) : ℂ) *
          Complex.cos ((a * Real.cosh w * Real.exp u : ℝ) : ℂ)) * g.profile u)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun w => Eventually.of_forall
      (norm_dampedCosine_log_integrand_le g hε (mul_pos ha (Real.cosh_pos w)).le))
  · exact g.integrable.norm
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun w : ℝ => ((Real.exp (-ε * (a * Real.cosh w * Real.exp u)) : ℂ) *
        Complex.cos ((a * Real.cosh w * Real.exp u : ℝ) : ℂ)) * g.profile u) := by fun_prop
      exact hc.continuousAt)

set_option maxHeartbeats 800000 in
lemma norm_scaledOrderCosine_integrand_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {a : ℝ}
    (ha : 1 ≤ a) {ν : ℂ} (hν : |ν.re| ≤ 1) {ε v : ℝ} (hε : 0 ≤ ε) (hv : 0 ≤ v) :
    ‖Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (a * Real.cosh v)‖ ≤
      (4 * physicalDensitySecondBudget g) * Real.exp (-v) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hB : 0 ≤ physicalDensitySecondBudget g := integral_nonneg (fun _ => norm_nonneg _)
  have hden : Real.cosh v ^ 2 ≤ (a * Real.cosh v) ^ 2 :=
    pow_le_pow_left₀ (Real.cosh_pos v).le (le_mul_of_one_le_left (Real.cosh_pos v).le ha) 2
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_physicalDampedCosine_le g hY hε (mul_pos ha0 (Real.cosh_pos v)))
    (norm_nonneg _)).trans
  calc
    _ ≤ ‖Complex.cosh (ν * (v : ℂ))‖ * (physicalDensitySecondBudget g / Real.cosh v ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB (sq_pos_of_pos (Real.cosh_pos _)) hden) (norm_nonneg _)
    _ = physicalDensitySecondBudget g * (‖Complex.cosh (ν * (v : ℂ))‖ / Real.cosh v ^ 2) := by ring
    _ ≤ physicalDensitySecondBudget g * (4 * Real.exp (-v)) :=
      mul_le_mul_of_nonneg_left (cosh_order_quadratic_majorant hν hv) hB
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem scaledOrderCosine_integral_tendsto_zero {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) {ν : ℂ} (hν : |ν.re| ≤ 1) :
    Tendsto (fun ε : ℝ => ∫ v : ℝ in Ici 0,
      Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (a * Real.cosh v)) (𝓝[>] 0)
      (𝓝 (∫ v : ℝ in Ici 0, Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g 0 (a * Real.cosh v))) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hi : IntegrableOn (fun v : ℝ => (4 * physicalDensitySecondBudget g) * Real.exp (-v)) (Ici 0) := by
    have he : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    exact he.const_mul _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v : ℝ => (4 * physicalDensitySecondBudget g) * Real.exp (-v)) ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((by fun_prop : Continuous (fun v : ℝ => Complex.cosh (ν * (v : ℂ)))).mul
      (continuous_physicalDampedCosine_scaled_cosh g ha0 hε.le)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    exact norm_scaledOrderCosine_integrand_le g hY ha hν hε.le hv
  · exact Eventually.of_forall (fun v =>
      (physicalDampedCosine_tendsto_zero g (mul_pos ha0 (Real.cosh_pos v)).le).const_mul _)

set_option maxHeartbeats 800000 in
theorem sameSignTransform_dilated_eq_orderCosine {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) {t : ℂ} (ht : t ≠ 0)
    (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    sameSignTransform (dilatedPhysical g a) t = -2 * ∫ v : ℝ in Ici 0,
      Complex.cosh ((2 * Complex.I * t) * (v : ℂ)) * physicalCosineSource g (a * Real.cosh v) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hν' : |(2 * Complex.I * t).re| ≤ 1 := by
    change -(1 / 2 : ℝ) < (2 * Complex.I * t).re ∧ (2 * Complex.I * t).re < 1 / 2 at hν
    exact abs_le.mpr ⟨by linarith [hν.1], by linarith [hν.2]⟩
  have hlim := (scaledOrderCosine_integral_tendsto_zero g hY ha hν').const_mul (2 : ℂ)
  have hlim' : Tendsto (complexDilatedKAbelAverage g a (2 * Complex.I * t)) (𝓝[>] 0)
      (𝓝 (2 * ∫ v : ℝ in Ici 0,
        Complex.cosh ((2 * Complex.I * t) * (v : ℂ)) * physicalDampedCosine g 0 (a * Real.cosh v))) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (complexDilatedKAbelAverage_eq_orderCosine g hY ha0 (2 * Complex.I * t) hε).symm
  have hh := tendsto_nhds_unique (complexDilatedKAbelAverage_tendsto g ha0 ht hν hs) hlim'
  simp only [physicalDampedCosine_zero] at hh
  linear_combination -hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSchwartzHeat.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


set_option maxHeartbeats 800000 in
def schwartzCoshVector (F : SchwartzMap ℝ ℂ) (u : ℝ) : ℂ := F (Real.cosh u)
set_option maxHeartbeats 800000 in
def schwartzHeatVector (F : SchwartzMap ℝ ℂ) (u : ℝ) : ℂ := Real.sinh u • F (Real.cosh u)

set_option maxHeartbeats 800000 in
lemma continuous_schwartzCoshVector (F : SchwartzMap ℝ ℂ) : Continuous (schwartzCoshVector F) :=
  F.continuous.comp Real.continuous_cosh

set_option maxHeartbeats 800000 in
lemma continuous_schwartzHeatVector (F : SchwartzMap ℝ ℂ) : Continuous (schwartzHeatVector F) :=
  Real.continuous_sinh.smul (continuous_schwartzCoshVector F)

set_option maxHeartbeats 800000 in
lemma schwartzHeatVector_neg (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    schwartzHeatVector F (-u) = -schwartzHeatVector F u := by
  simp only [schwartzHeatVector, Real.sinh_neg, Real.cosh_neg, neg_smul]

set_option maxHeartbeats 800000 in
lemma exp_abs_le_two_cosh (u : ℝ) : Real.exp |u| ≤ 2 * Real.cosh u := by
  rw [← Real.cosh_abs u, Real.cosh_eq]
  linarith [Real.exp_pos (-|u|)]

set_option maxHeartbeats 800000 in
lemma norm_schwartzCoshVector_le (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    ‖schwartzCoshVector F u‖ ≤ (2 * (SchwartzMap.seminorm ℂ 1 0) F) * Real.exp (-|u|) := by
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 1 (Real.cosh u)
  rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos u), pow_one] at hs
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ ‖F (Real.cosh u)‖ * (2 * Real.cosh u) := mul_le_mul_of_nonneg_left (exp_abs_le_two_cosh u) (norm_nonneg _)
    _ ≤ _ := by nlinarith

set_option maxHeartbeats 800000 in
lemma norm_schwartzHeatVector_le (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    ‖schwartzHeatVector F u‖ ≤ (2 * (SchwartzMap.seminorm ℂ 2 0) F) * Real.exp (-|u|) := by
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 2 (Real.cosh u)
  rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos u)] at hs
  have hsc : |Real.sinh u| ≤ Real.cosh u := by
    nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u, abs_nonneg (Real.sinh u), sq_abs (Real.sinh u)]
  have hm : ‖schwartzHeatVector F u‖ * Real.cosh u ≤ (SchwartzMap.seminorm ℂ 2 0) F := by
    rw [schwartzHeatVector, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ Real.cosh u * ‖F (Real.cosh u)‖ * Real.cosh u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc (norm_nonneg _)) (Real.cosh_pos u).le
      _ = (Real.cosh u) ^ 2 * ‖F (Real.cosh u)‖ := by ring
      _ ≤ _ := hs
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ ‖schwartzHeatVector F u‖ * (2 * Real.cosh u) :=
      mul_le_mul_of_nonneg_left (exp_abs_le_two_cosh u) (norm_nonneg _)
    _ ≤ _ := by nlinarith

set_option maxHeartbeats 800000 in
lemma integrable_of_abs_exp_bound {f : ℝ → ℂ} (hc : Continuous f) {C : ℝ}
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C * Real.exp (-|u|)) : Integrable f := by
  have hm : IntegrableOn f (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).const_mul C).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    simpa only [one_mul, abs_of_nonpos (show u ≤ 0 from hu), neg_neg] using hb u
  have hp : IntegrableOn f (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul C).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa only [neg_one_mul, abs_of_pos (show 0 < u from hu)] using hb u
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

set_option maxHeartbeats 800000 in
theorem integrable_schwartzCoshVector (F : SchwartzMap ℝ ℂ) : Integrable (schwartzCoshVector F) :=
  integrable_of_abs_exp_bound (continuous_schwartzCoshVector F) (norm_schwartzCoshVector_le F)

set_option maxHeartbeats 800000 in
theorem integrable_schwartzHeatVector (F : SchwartzMap ℝ ℂ) : Integrable (schwartzHeatVector F) :=
  integrable_of_abs_exp_bound (continuous_schwartzHeatVector F) (norm_schwartzHeatVector_le F)

set_option maxHeartbeats 800000 in
def schwartzHeatJet (F : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun q : ℝ => (q : ℂ)) F +
    SchwartzMap.smulLeftCLM ℂ (fun q : ℝ => ((q ^ 2 - 1 : ℝ) : ℂ)) (SchwartzMap.derivCLM ℂ ℂ F)

set_option maxHeartbeats 800000 in
lemma schwartzHeatJet_apply (F : SchwartzMap ℝ ℂ) (q : ℝ) :
    schwartzHeatJet F q = (q : ℂ) * F q + ((q ^ 2 - 1 : ℝ) : ℂ) * deriv F q := by
  simp only [schwartzHeatJet, add_apply, SchwartzMap.smulLeftCLM_apply (by fun_prop :
    (fun q : ℝ => (q : ℂ)).HasTemperateGrowth), SchwartzMap.smulLeftCLM_apply (by fun_prop :
    (fun q : ℝ => ((q ^ 2 - 1 : ℝ) : ℂ)).HasTemperateGrowth), SchwartzMap.derivCLM_apply, smul_eq_mul]

set_option maxHeartbeats 800000 in
theorem hasDerivAt_schwartzCoshVector (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    HasDerivAt (schwartzCoshVector F) (schwartzHeatVector (SchwartzMap.derivCLM ℂ ℂ F) u) u := by
  exact (((F.smooth ⊤).differentiable (by simp) (Real.cosh u)).hasDerivAt).scomp u (Real.hasDerivAt_cosh u)

set_option maxHeartbeats 800000 in
theorem hasDerivAt_schwartzHeatVector (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    HasDerivAt (schwartzHeatVector F) (schwartzCoshVector (schwartzHeatJet F) u) u := by
  have hd := (Real.hasDerivAt_sinh u).smul
    ((((F.smooth ⊤).differentiable (by simp) (Real.cosh u)).hasDerivAt).scomp u (Real.hasDerivAt_cosh u))
  convert! hd using 1
  rw [schwartzCoshVector, schwartzHeatJet_apply]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, Function.comp_apply]
  have hh : ((Real.cosh u : ℂ) ^ 2 - 1) = (Real.sinh u : ℂ) ^ 2 := by
    exact_mod_cast (show Real.cosh u ^ 2 - 1 = Real.sinh u ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq u])
  rw [hh]
  ring

set_option maxHeartbeats 800000 in
lemma deriv_schwartzCoshVector (F : SchwartzMap ℝ ℂ) :
    deriv (schwartzCoshVector F) = schwartzHeatVector (SchwartzMap.derivCLM ℂ ℂ F) :=
  funext (fun u => (hasDerivAt_schwartzCoshVector F u).deriv)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSchwartzHeatFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform


set_option maxHeartbeats 800000 in
theorem integrable_fourier_of_second_derivative {f g h : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (hfg : ∀ u : ℝ, HasDerivAt f (g u) u) (hgh : ∀ u : ℝ, HasDerivAt g (h u) u) :
    Integrable (𝓕 f) := by
  have hd1 : deriv f = g := funext (fun u => (hfg u).deriv)
  have hd2 : deriv g = h := funext (fun u => (hgh u).deriv)
  have hF1 := Real.fourier_deriv hf (fun u => (hfg u).differentiableAt) (by rw [hd1]; exact hg)
  have hF2 := Real.fourier_deriv hg (fun u => (hgh u).differentiableAt) (by rw [hd2]; exact hh)
  rw [hd1] at hF1
  rw [hd2] at hF2
  let C : ℝ := (∫ u : ℝ, ‖f u‖) + ∫ u : ℝ, ‖h u‖
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  apply (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun w => by
    have hA : ‖(2 * Real.pi * Complex.I * (w : ℂ) : ℂ)‖ = 2 * Real.pi * |w| := by
      simp only [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have hE : 𝓕 h w = (2 * Real.pi * Complex.I * (w : ℂ)) *
        ((2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 f w) := by
      rw [congrFun hF2 w, congrFun hF1 w]
      rfl
    have h2 := Real.norm_fourier_le_integral_norm h w
    rw [hE, norm_mul, hA, norm_mul, hA] at h2
    have h0 := Real.norm_fourier_le_integral_norm f w
    have hpi : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    have h2' : w ^ 2 * ‖𝓕 f w‖ ≤ ∫ u : ℝ, ‖h u‖ := by
      calc
        _ ≤ (2 * Real.pi) ^ 2 * (w ^ 2 * ‖𝓕 f w‖) :=
          le_mul_of_one_le_left (by positivity) hpi
        _ = (2 * Real.pi * |w|) * ((2 * Real.pi * |w|) * ‖𝓕 f w‖) := by rw [← sq_abs w]; ring
        _ ≤ _ := h2
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < 1 + w ^ 2)).mpr
    dsimp only [C]
    nlinarith)

set_option maxHeartbeats 800000 in
theorem integrable_schwartzHeatVector_fourier (F : SchwartzMap ℝ ℂ) :
    Integrable (𝓕 (schwartzHeatVector F)) :=
  integrable_fourier_of_second_derivative (integrable_schwartzHeatVector F)
    (integrable_schwartzCoshVector (schwartzHeatJet F))
    (integrable_schwartzHeatVector (SchwartzMap.derivCLM ℂ ℂ (schwartzHeatJet F)))
    (hasDerivAt_schwartzHeatVector F) (hasDerivAt_schwartzCoshVector (schwartzHeatJet F))

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSchwartzGreen.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate


set_option maxHeartbeats 800000 in
def schwartzHeatGreenKernel (F G : SchwartzMap ℝ ℂ) (p : ℝ × ℝ) : ℂ :=
  (symmetricAbelGreen (Real.cosh p.1) (Real.cosh p.2) : ℂ) *
    (schwartzHeatVector F p.1 * conj (schwartzHeatVector G p.2))

set_option maxHeartbeats 800000 in
lemma schwartzHeatGreenKernel_eq_pullback (F G : SchwartzMap ℝ ℂ) :
    schwartzHeatGreenKernel F G = coshPairPullback (schwartzAbelGreenEnergyKernel F G) := by
  funext p
  simp only [schwartzHeatGreenKernel, coshPairPullback, schwartzAbelGreenEnergyKernel,
    schwartzHeatVector, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

set_option maxHeartbeats 800000 in
theorem integrable_schwartzHeatGreenKernel (F G : SchwartzMap ℝ ℂ) :
    Integrable (schwartzHeatGreenKernel F G)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [schwartzHeatGreenKernel_eq_pullback]
  apply integrable_coshPairPullback (measurable_schwartzAbelGreenEnergyKernel F G)
  have hh := (integrable_schwartzAbelGreenEnergyKernel F G).restrict (s := Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ))
  simpa only [Measure.prod_restrict] using hh

set_option maxHeartbeats 800000 in
def schwartzHeatLogDifferenceKernel (F G : SchwartzMap ℝ ℂ) (p : ℝ × ℝ) : ℂ :=
  ((logTanhKernel (p.1 + p.2) - logTanhKernel (p.1 - p.2) : ℝ) : ℂ) *
    (schwartzHeatVector F p.1 * conj (schwartzHeatVector G p.2))

set_option maxHeartbeats 800000 in
lemma schwartzHeatGreenKernel_ae (F G : SchwartzMap ℝ ℂ) :
    schwartzHeatGreenKernel F G =ᵐ[(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))]
      fun p => (1 / 2 : ℂ) * schwartzHeatLogDifferenceKernel F G p := by
  have hn : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))), p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
    exact Eventually.of_forall (fun u => (ae_restrict_of_ae (volume.ae_ne u)).mono (fun v hv => hv.symm))
  have hp : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))),
      p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  filter_upwards [hn, hp] with p hne hp
  dsimp only [schwartzHeatGreenKernel, schwartzHeatLogDifferenceKernel]
  rw [symmetricAbelGreen_hyperbolic hp.1 hp.2 hne, Complex.ofReal_mul]
  norm_num
  ring

set_option maxHeartbeats 800000 in
theorem integrable_schwartzHeatLogDifferenceKernel (F G : SchwartzMap ℝ ℂ) :
    Integrable (schwartzHeatLogDifferenceKernel F G)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hh := ((integrable_schwartzHeatGreenKernel F G).congr (schwartzHeatGreenKernel_ae F G)).const_mul (2 : ℂ)
  simpa only [show (fun p : ℝ × ℝ => (2 : ℂ) * ((1 / 2 : ℂ) * schwartzHeatLogDifferenceKernel F G p)) =
    schwartzHeatLogDifferenceKernel F G from funext (fun p => by ring)] using hh

set_option maxHeartbeats 800000 in
theorem schwartzAbelEnergy_eq_heatLogDifference (F G : SchwartzMap ℝ ℂ) :
    (∫ q : ℝ in Ioi 1, (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
      conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t))) =
      (1 / 2 : ℂ) * ∫ p : ℝ × ℝ, schwartzHeatLogDifferenceKernel F G p
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [schwartzAbelEnergy_eq_green, integral_schwartzAbelGreenEnergyKernel_hyperbolic]
  change (∫ u : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, schwartzHeatGreenKernel F G (u, v)) = _
  rw [← integral_prod _ (integrable_schwartzHeatGreenKernel F G),
    integral_congr_ae (schwartzHeatGreenKernel_ae F G), integral_const_mul]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignShiftSchwartz.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 700000 in
def unitBesselRadius (z : ℂ) : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)

set_option maxHeartbeats 700000 in
lemma unitBesselRadius_temperate : Function.HasTemperateGrowth unitBesselRadius := by
  change Function.HasTemperateGrowth (fun z : ℂ => Real.sqrt (1 + ‖z‖ ^ 2))
  simp_rw [Real.sqrt_eq_rpow]
  exact Function.hasTemperateGrowth_one_add_norm_sq_rpow ℂ (1 / 2)

set_option maxHeartbeats 700000 in
lemma unitBesselRadius_proper :
    ∃ (k : ℕ) (C : ℝ), ∀ z : ℂ, ‖z‖ ≤ C * (1 + ‖unitBesselRadius z‖) ^ k := by
  refine ⟨1, 1, fun z => ?_⟩
  rw [pow_one, one_mul, Real.norm_eq_abs, unitBesselRadius,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.le_sqrt_of_sq_le (by linarith : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 2)).trans
    (le_add_of_nonneg_left zero_le_one)

set_option maxHeartbeats 700000 in
def radialBesselLift (F : SchwartzMap ℝ ℂ) : SchwartzMap ℂ ℂ :=
  SchwartzMap.compCLM ℂ unitBesselRadius_temperate unitBesselRadius_proper F

set_option maxHeartbeats 700000 in
lemma radialBesselLift_apply (F : SchwartzMap ℝ ℂ) (z : ℂ) :
    radialBesselLift F z = F (Real.sqrt (1 + ‖z‖ ^ 2)) := rfl

set_option maxHeartbeats 700000 in
def shiftedHankelFrequency {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℂ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (complexPositiveScaleEquiv (2 * Real.pi) (by positivity))
    (radialBesselLift (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (positiveScaleEquiv (1 / (2 * Real.pi)) (by positivity))
      (realAxisSchwartz (𝓕 (radialHankelSchwartz g hY)))))

set_option maxHeartbeats 700000 in
lemma shiftedHankelFrequency_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (z : ℂ) :
    shiftedHankelFrequency g hY z = (2 * Real.pi : ℂ) *
      hankelSourceTransform g (Real.sqrt (1 + (2 * Real.pi * ‖z‖) ^ 2)) := by
  have hreal : ∀ (G : SchwartzMap ℂ ℂ) (t : ℝ), realAxisSchwartz G t = G t := fun _ _ => rfl
  rw [shiftedHankelFrequency, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    radialBesselLift_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    hreal]
  change (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ)
    (((1 / (2 * Real.pi)) * Real.sqrt (1 + ‖(2 * Real.pi : ℝ) • z‖ ^ 2) : ℝ) : ℂ) = _
  rw [radialHankelSchwartz_fourier_real, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 2
  field_simp [Real.pi_ne_zero]

set_option maxHeartbeats 700000 in
lemma shiftedHankelFrequency_real {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (r : ℝ) :
    shiftedHankelFrequency g hY r = (2 * Real.pi : ℂ) *
      hankelSourceTransform g (Real.sqrt (1 + (2 * Real.pi * r) ^ 2)) := by
  rw [shiftedHankelFrequency_apply, Complex.norm_real, Real.norm_eq_abs]
  congr 3
  rw [mul_pow, mul_pow, sq_abs]
  ring

set_option maxHeartbeats 700000 in
lemma shiftedHankelFrequency_norm {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (z : ℂ) :
    shiftedHankelFrequency g hY z = shiftedHankelFrequency g hY (‖z‖ : ℝ) := by
  simp only [shiftedHankelFrequency_apply, Complex.norm_of_nonneg (norm_nonneg z)]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignMehlerHalf.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


set_option maxHeartbeats 700000 in
lemma integrable_mehlerRow_complex {ν : ℂ} (hν : |ν.re| < 1) (A : ℝ) :
    Integrable (fun v : ℝ => Complex.exp (ν * (v : ℂ)) * mehlerRow A v) := by
  apply ((integrable_mehlerComplexJoint hν A).integral_prod_left.const_mul (Real.pi : ℂ)⁻¹).congr
  apply Eventually.of_forall
  intro v
  dsimp only
  simp_rw [mehlerComplexJoint_eq, integral_const_mul, integral_mehlerSechJoint]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

set_option maxHeartbeats 700000 in
def mehlerCoshRow (ν : ℂ) (A : ℝ) : ℂ :=
  ∫ v : ℝ in Ioi 0, Complex.cosh (ν * (v : ℂ)) * mehlerRow A v

set_option maxHeartbeats 700000 in
lemma mehlerRow_even (A v : ℝ) : mehlerRow A (-v) = mehlerRow A v := by
  simp only [mehlerRow, Real.sinh_neg, neg_sq]

set_option maxHeartbeats 700000 in
theorem mehlerCoshRow_eq_angular {ν : ℂ} (hν : |ν.re| < 1) (A : ℝ) :
    mehlerCoshRow ν A = (1 / 2 : ℂ) * (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹ *
      ∫ θ : ℝ in 0..Real.pi, mehlerComplexAngle ν A θ := by
  have hh := integral_eq_positive_pair (integrable_mehlerRow_complex hν A)
  have he (v : ℝ) : Complex.exp (ν * (v : ℂ)) * mehlerRow A v +
      Complex.exp (ν * ((-v : ℝ) : ℂ)) * mehlerRow A (-v) =
        (2 : ℂ) * (Complex.cosh (ν * (v : ℂ)) * mehlerRow A v) := by
    rw [mehlerRow_even, Complex.ofReal_neg, mul_neg, ← add_mul, ← Complex.two_cosh]
    ring
  simp_rw [he] at hh
  rw [integral_const_mul, integral_mehlerRow_complex hν] at hh
  change (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹ *
    (∫ θ : ℝ in 0..Real.pi, mehlerComplexAngle ν A θ) = 2 * mehlerCoshRow ν A at hh
  linear_combination -hh / 2

set_option maxHeartbeats 700000 in
lemma integrable_mehlerCoshRow {ν : ℂ} (hν : |ν.re| < 1) (A : ℝ) :
    IntegrableOn (fun v : ℝ => Complex.cosh (ν * (v : ℂ)) * mehlerRow A v) (Ioi 0) := by
  have hn : |(-ν).re| < 1 := by simpa only [Complex.neg_re, abs_neg] using hν
  apply (((integrable_mehlerRow_complex hν A).add (integrable_mehlerRow_complex hn A)).div_const
    (2 : ℂ)).integrableOn.congr
  apply Eventually.of_forall
  intro v
  simp only [neg_mul, Pi.add_apply]
  rw [← add_mul, ← Complex.two_cosh]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignOrderSource.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 700000 in
lemma norm_exp_mul_schwartzCoshVector_le (F : SchwartzMap ℝ ℂ) {ν : ℂ}
    (hν : |ν.re| ≤ 1) (u : ℝ) :
    ‖Complex.exp (ν * (u : ℂ)) * schwartzCoshVector F u‖ ≤
      (4 * SchwartzMap.seminorm ℂ 2 0 F) * Real.exp (-|u|) := by
  have he : (ν * (u : ℂ)).re ≤ |u| := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg u) hν))
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 2 (Real.cosh u)
  rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos u)] at hs
  rw [norm_mul, Complex.norm_exp, Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos |u|)).mpr
  calc
    _ ≤ (Real.exp |u| * ‖schwartzCoshVector F u‖) * Real.exp |u| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (norm_nonneg _)) (Real.exp_pos _).le
    _ = (Real.exp |u|) ^ 2 * ‖F (Real.cosh u)‖ := by dsimp only [schwartzCoshVector]; ring
    _ ≤ (2 * Real.cosh u) ^ 2 * ‖F (Real.cosh u)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le (exp_abs_le_two_cosh u) 2) (norm_nonneg _)
    _ = 4 * ((Real.cosh u) ^ 2 * ‖F (Real.cosh u)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

set_option maxHeartbeats 700000 in
lemma integrable_exp_mul_schwartzCoshVector (F : SchwartzMap ℝ ℂ) {ν : ℂ} (hν : |ν.re| ≤ 1) :
    Integrable (fun u : ℝ => Complex.exp (ν * (u : ℂ)) * schwartzCoshVector F u) := by
  have hc : Continuous (fun u : ℝ => Complex.exp (ν * (u : ℂ)) * schwartzCoshVector F u) :=
    (by fun_prop : Continuous (fun u : ℝ => Complex.exp (ν * (u : ℂ)))).mul (continuous_schwartzCoshVector F)
  exact integrable_of_abs_exp_bound hc (norm_exp_mul_schwartzCoshVector_le F hν)

set_option maxHeartbeats 700000 in
def complexOrderSource {Y : ℝ} (g : LogTest Y) (ν : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.exp (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u)

set_option maxHeartbeats 700000 in
lemma integrable_complexOrderSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| ≤ 1) :
    Integrable (fun u : ℝ => Complex.exp (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u)) := by
  have hh := integrable_exp_mul_schwartzCoshVector (physicalCosineSchwartz g hY) hν
  change Integrable (fun u : ℝ => Complex.exp (ν * (u : ℂ)) *
    physicalCosineSchwartz g hY (Real.cosh u)) at hh
  simpa only [physicalCosineSchwartz_apply] using hh

set_option maxHeartbeats 700000 in
lemma complexOrderSource_eq_cosh {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| ≤ 1) :
    complexOrderSource g ν = 2 * ∫ u : ℝ in Ici 0,
      Complex.cosh (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u) := by
  have hh := integral_eq_positive_pair (integrable_complexOrderSource g hY hν)
  have he (u : ℝ) : Complex.exp (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u) +
      Complex.exp (ν * ((-u : ℝ) : ℂ)) * physicalCosineSource g (Real.cosh (-u)) =
        (2 : ℂ) * (Complex.cosh (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u)) := by
    rw [Real.cosh_neg, Complex.ofReal_neg, mul_neg, ← add_mul, ← Complex.two_cosh]
    ring
  simp_rw [he] at hh
  rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi] at hh
  exact hh

set_option maxHeartbeats 700000 in
theorem sameSignTransform_eq_neg_complexOrderSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {t : ℂ} (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    sameSignTransform g.physical t = -complexOrderSource g (2 * Complex.I * t) := by
  have hbound : |(2 * Complex.I * t).re| ≤ 1 := by
    have hh := hν
    change -(1 / 2 : ℝ) < (2 * Complex.I * t).re ∧ (2 * Complex.I * t).re < 1 / 2 at hh
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [sameSignTransform_eq_orderCosine g hY ht hν hs, complexOrderSource_eq_cosh g hY hbound]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSourceHolomorphy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 700000 in
def nAtiveSourceOrderStrip : Set ℂ := {ν | |ν.re| < 1}

set_option maxHeartbeats 700000 in
lemma isOpen_nAtiveSourceOrderStrip : IsOpen nAtiveSourceOrderStrip :=
  isOpen_lt Complex.continuous_re.abs continuous_const

set_option maxHeartbeats 700000 in
lemma convex_nAtiveSourceOrderStrip : Convex ℝ nAtiveSourceOrderStrip := by
  have hs : nAtiveSourceOrderStrip = {ν : ℂ | -1 < ν.re} ∩ {ν : ℂ | ν.re < 1} := by
    ext ν
    simp only [nAtiveSourceOrderStrip, mem_ofPred_eq, mem_inter_iff, abs_lt]
  rw [hs]
  exact (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 1)

set_option maxHeartbeats 700000 in
lemma isPreconnected_nAtiveSourceOrderStrip : IsPreconnected nAtiveSourceOrderStrip :=
  convex_nAtiveSourceOrderStrip.isPreconnected

set_option maxHeartbeats 700000 in
theorem differentiableAt_complexOrderSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : ν ∈ nAtiveSourceOrderStrip) :
    DifferentiableAt ℂ (complexOrderSource g) ν := by
  let F := physicalCosineSchwartz g hY
  let bound : ℝ → ℝ := fun u => (4 * SchwartzMap.seminorm ℂ 2 0 F) * Real.exp (-|u|)
  have hb : Integrable bound := by
    simpa only [bound, neg_one_mul] using
      (integrable_exp_neg_abs_expansion (a := 1) (by norm_num)).const_mul
        (4 * SchwartzMap.seminorm ℂ 2 0 F)
  change DifferentiableAt ℂ (fun w => ∫ u : ℝ,
    Complex.exp (w * (u : ℂ)) * physicalCosineSource g (Real.cosh u)) ν
  apply (Erdos287.TauCetiPort.ComplexIntegral.hasDerivAt_integral_of_dominated_of_differentiableOn
    (U := nAtiveSourceOrderStrip) (bound := bound) isOpen_nAtiveSourceOrderStrip hν
    (fun w hw => (integrable_complexOrderSource g hY (le_of_lt hw)).aestronglyMeasurable)
    (Eventually.of_forall fun u w hw => ?_) hb
    (Eventually.of_forall fun u => ?_)).differentiableAt
  · simpa only [bound, F, schwartzCoshVector, physicalCosineSchwartz_apply] using
      norm_exp_mul_schwartzCoshVector_le F (le_of_lt hw) u
  · exact (show Differentiable ℂ (fun w : ℂ =>
      Complex.exp (w * (u : ℂ)) * physicalCosineSource g (Real.cosh u)) by
        fun_prop).differentiableOn

set_option maxHeartbeats 700000 in
theorem analyticOnNhd_complexOrderSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    AnalyticOnNhd ℂ (complexOrderSource g) nAtiveSourceOrderStrip := by
  apply (Complex.analyticOnNhd_iff_differentiableOn isOpen_nAtiveSourceOrderStrip).2
  intro ν hν
  exact (differentiableAt_complexOrderSource g hY hν).differentiableWithinAt

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/DoubleHeight/SourceHankelHalfPlane.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial BesselTransform
open scoped Topology


set_option maxHeartbeats 1000000 in
def unitHankelShiftSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℂ ℂ :=
  (2 * Real.pi : ℂ)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (complexPositiveScaleEquiv (1 / (2 * Real.pi)) (by positivity)) (shiftedHankelFrequency g hY)

set_option maxHeartbeats 1000000 in
lemma unitHankelShiftSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (z : ℂ) :
    unitHankelShiftSchwartz g hY z = hankelSourceTransform g (Real.sqrt (1 + ‖z‖ ^ 2)) := by
  change (2 * Real.pi : ℂ)⁻¹ *
    shiftedHankelFrequency g hY ((1 / (2 * Real.pi) : ℝ) • z) = _
  rw [shiftedHankelFrequency_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have hs : 2 * Real.pi * ((1 / (2 * Real.pi)) * ‖z‖) = ‖z‖ := by
    field_simp
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [hs, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

set_option maxHeartbeats 1000000 in
lemma unitHankelShiftSchwartz_real {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (r : ℝ) :
    unitHankelShiftSchwartz g hY r = hankelSourceTransform g (Real.sqrt (1 + r ^ 2)) := by
  rw [unitHankelShiftSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

set_option maxHeartbeats 1000000 in
lemma unitHankelShiftSchwartz_norm {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (z : ℂ) :
    unitHankelShiftSchwartz g hY z = unitHankelShiftSchwartz g hY (‖z‖ : ℝ) := by
  rw [unitHankelShiftSchwartz_apply, unitHankelShiftSchwartz_real]

set_option maxHeartbeats 1000000 in
theorem sourceHankel_halfPlanePolar {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (F : ℝ → ℂ) (hF : Continuous F) {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    (∫ q in Ioi (0 : ℝ), ((q : ℂ) * hankelSourceTransform g (Real.sqrt (1 + q ^ 2))) *
      ∫ θ in (0 : ℝ)..Real.pi, F (q * Real.cos θ)) =
      ∫ x : ℝ, F x * ∫ y in Ioi (0 : ℝ),
        hankelSourceTransform g (Real.sqrt (1 + x ^ 2 + y ^ 2)) := by
  have hp := radialSchwartz_halfPlanePolar (unitHankelShiftSchwartz g hY)
    (unitHankelShiftSchwartz_norm g hY) F hF hbound
  have hn (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  simp only [unitHankelShiftSchwartz_real, unitHankelShiftSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, hn, ← add_assoc] at hp
  rw [hp]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by dsimp only; rw [integral_mul_const]; ring)

set_option maxHeartbeats 1000000 in
lemma integral_sinh_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x : ℝ, f x) = ∫ u : ℝ, Real.cosh u • f (Real.sinh u) := by
  have hh := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun u (_ : u ∈ (univ : Set ℝ)) => (Real.hasDerivAt_sinh u).hasDerivWithinAt)
    (Real.sinh_strictMono.monotone.monotoneOn univ) f
  simpa only [image_univ, Real.sinh_surjective.range_eq, Measure.restrict_univ] using hh

set_option maxHeartbeats 1000000 in
def sourceMehlerWeight (ν : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (ν * (Real.arsinh x : ℂ)) / (Real.cosh (Real.arsinh x) : ℂ)

set_option maxHeartbeats 1000000 in
lemma continuous_sourceMehlerWeight (ν : ℂ) : Continuous (sourceMehlerWeight ν) := by
  exact (Complex.continuous_exp.comp
    ((continuous_const : Continuous (fun _ : ℝ => ν)).mul
      (Complex.continuous_ofReal.comp Real.continuous_arsinh))).div
    (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp Real.continuous_arsinh)) (fun x => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')

set_option maxHeartbeats 1000000 in
lemma norm_sourceMehlerWeight_le_two {ν : ℂ} (hν : |ν.re| < 1) (x : ℝ) :
    ‖sourceMehlerWeight ν x‖ ≤ 2 := norm_exp_div_cosh_le_two hν _

set_option maxHeartbeats 1000000 in
theorem sourceHankel_mehlerPolar {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    (∫ q in Ioi (0 : ℝ), ((q : ℂ) * hankelSourceTransform g (Real.sqrt (1 + q ^ 2))) *
      ∫ θ in (0 : ℝ)..Real.pi, sourceMehlerWeight ν (q * Real.cos θ)) =
      ∫ u : ℝ, Complex.exp (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u) := by
  rw [sourceHankel_halfPlanePolar g hY (sourceMehlerWeight ν)
    (continuous_sourceMehlerWeight ν) (norm_sourceMehlerWeight_le_two hν)]
  have hrow (x : ℝ) : (∫ y in Ioi (0 : ℝ),
      hankelSourceTransform g (Real.sqrt (1 + x ^ 2 + y ^ 2))) =
        physicalCosineSource g (Real.cosh (Real.arsinh x)) := by
    rw [Real.cosh_arsinh, physicalCosineSource_eq_positive_hankelAbelRow g hY]
    simp only [hankelAbelRow, Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)]
  simp_rw [hrow]
  rw [integral_sinh_chart]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [sourceMehlerWeight]
  rw [Real.arsinh_sinh, Complex.real_smul]
  have hc : (Real.cosh u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'
  field_simp

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/ClassicalDI/Selberg/Projection.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set MaassPoincare MaassPoincare.SmallBandCompactness
open KuznetsovRadial SpectralResolution SpectralGap.FullBand

theorem projection_zero_of_eigengraph_orthogonal {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T < 1 / 4) (B : Set ℝ) (hB : MeasurableSet B)
    (hBT : B ⊆ Icc 0 T) (u : Lp ℂ 2 (quotientArea N))
    (hortho : ∀ lam ∈ B, ∀ v : Lp ℂ 2 (quotientArea N),
      (v, (lam : ℂ) • v) ∈ (surfaceLaplacian hN).graph → inner ℂ v u = 0) :
    surfaceSpectralProjection hN B hB u = 0 := by
  let P := surfaceSpectralProjection hN B hB
  have hfix : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (P u) = P u := by
    have hh := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u)
      (surfaceSpectralProjection_inter hN (Icc 0 T) B measurableSet_Icc hB)
    simpa only [inter_eq_right.mpr hBT, mul_apply_eq_comp, P] using hh.symm
  have hc (i : Fin (Module.finrank ℂ (surfaceBandSpace hN T))) :
      (eigenbasis hN hT0 hT).repr (packet hN T (P u)) i = 0 := by
    rw [OrthonormalBasis.repr_apply_apply]
    change inner ℂ (eigenbasis hN hT0 hT i).val
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (P u)) = 0
    rw [hfix]
    have hh := (surfaceSpectralProjection_isStarProjection hN B hB).isSelfAdjoint.isSymmetric
      (eigenbasis hN hT0 hT i).val u
    calc
      inner ℂ (eigenbasis hN hT0 hT i).val (P u) =
          inner ℂ (surfaceSpectralProjection hN B hB (eigenbasis hN hT0 hT i).val) u := hh.symm
      _ = 0 := by
        rw [projection_eigengraph hN (eigenvalues_mem_Icc hN hT0 hT i).1
          _ (eigenbasis_graph hN hT0 hT i) B hB]
        split_ifs with hm
        · exact hortho _ hm _ (eigenbasis_graph hN hT0 hT i)
        · exact inner_zero_left _
  change P u = 0
  rw [← hfix, finite_expansion hN hT0 hT]
  exact Finset.sum_eq_zero (fun i _ => by rw [hc i, zero_smul])

theorem projection_zero_of_atoms {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T < 1 / 4) (B : Set ℝ) (hB : MeasurableSet B)
    (hBT : B ⊆ Icc 0 T) (u : Lp ℂ 2 (quotientArea N))
    (hatoms : ∀ lam ∈ B,
      surfaceSpectralProjection hN {lam} (measurableSet_singleton lam) u = 0) :
    surfaceSpectralProjection hN B hB u = 0 := by
  apply projection_zero_of_eigengraph_orthogonal hN hT0 hT B hB hBT u
  intro lam hlam v hg
  have he := projection_eigengraph hN (hBT hlam).1 v hg {lam} (measurableSet_singleton lam)
  simp only [mem_singleton_iff, ite_true] at he
  have hh := (surfaceSpectralProjection_isStarProjection hN {lam}
    (measurableSet_singleton lam)).isSelfAdjoint.isSymmetric v u
  calc
    inner ℂ v u = inner ℂ (surfaceSpectralProjection hN {lam}
        (measurableSet_singleton lam) v) u := congrArg (fun w => inner ℂ w u) he.symm
    _ = inner ℂ v (surfaceSpectralProjection hN {lam}
        (measurableSet_singleton lam) u) := hh
    _ = 0 := by rw [hatoms lam hlam, inner_zero_right]

end
end Erdos287.ClassicalDI.Selberg
end

