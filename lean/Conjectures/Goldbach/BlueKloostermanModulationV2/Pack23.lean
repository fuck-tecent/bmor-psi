import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Compact
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack13
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack19
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack20
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 23 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/BesselConnection/Connection.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open BesselTransform BesselSeries

theorem K_eq_I_connection {ν : ℂ} (hν : ν ∈ orderStrip)
    (hSin : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {x : ℝ}
    (hx : 0 < x) (hx' : x < 1 / 4) :
    K ν x = (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)) *
      (I (-ν) x - I ν x) := by
  have hp := wronskian_K_I hν hx hx'
  have hm := wronskian_K_I (neg_mem_orderStrip.mpr hν) hx hx'
  have hm' : wronskian (K ν) (firstDerivative ν)
      (fun x => I (-ν) x) (fun x => IFirst (-ν) x) x = 1 := by
    simpa only [wronskian, K_neg_order, firstDerivative_neg_order] using hm
  exact K_eq_connection_of_wronskians hSin hp hm' (wronskian_I_neg_I hν hx hx')

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/SpectralKernel/ComplexWhittaker.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

lemma norm_complex_firstDerivative_le (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖BesselConnection.firstDerivative ν x‖ ≤ K (|ν.re| + 1) x := by
  calc
    _ ≤ ∫ v in Ici (0 : ℝ), ‖BesselConnection.firstIntegrand ν x v‖ :=
      norm_integral_le_integral_norm _
    _ ≤ K (|ν.re| + 1) x := by
      apply integral_mono_ae (BesselConnection.integrable_firstIntegrand ν hx).norm
        (integrable_integrand (|ν.re| + 1) hx)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
      exact BesselConnection.norm_firstIntegrand_le ν le_rfl hv

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralKernel/ComplexDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open Set Filter
open scoped Topology

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/KuznetsovRadial/SpectralOrder.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

open Set Filter
open scoped Topology ComplexConjugate

namespace Erdos287.KuznetsovRadial

def spectralOrder (r : ℝ) : ℂ :=
  (Real.sqrt (1 / 4 - r) : ℂ) + (Real.sqrt (r - 1 / 4) : ℂ) * Complex.I

lemma spectralOrder_continuous : Continuous spectralOrder := by
  unfold spectralOrder
  fun_prop

lemma spectralOrder_of_le {r : ℝ} (hr : r ≤ 1 / 4) :
    spectralOrder r = (Real.sqrt (1 / 4 - r) : ℂ) := by
  simp only [spectralOrder, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hr), Complex.ofReal_zero,
    zero_mul, add_zero]

lemma spectralOrder_of_ge {r : ℝ} (hr : 1 / 4 ≤ r) :
    spectralOrder r = (Real.sqrt (r - 1 / 4) : ℂ) * Complex.I := by
  simp only [spectralOrder, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hr), Complex.ofReal_zero,
    zero_add]

lemma spectralOrder_sq (r : ℝ) : spectralOrder r ^ 2 = ((1 / 4 - r : ℝ) : ℂ) := by
  rcases le_total r (1 / 4) with hr | hr
  · rw [spectralOrder_of_le hr, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hr)]
  · rw [spectralOrder_of_ge hr, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (sub_nonneg.mpr hr)]
    push_cast
    ring

lemma spectralOrder_conj (r : ℝ) :
    conj (spectralOrder r) = spectralOrder r ∨ conj (spectralOrder r) = -spectralOrder r := by
  rcases le_total r (1 / 4) with hr | hr
  · left
    rw [spectralOrder_of_le hr, Complex.conj_ofReal]
  · right
    rw [spectralOrder_of_ge hr, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

lemma K_spectralOrder_real (r x : ℝ) :
    ((BesselTransform.K (spectralOrder r) x).re : ℂ) = BesselTransform.K (spectralOrder r) x := by
  have he : conj (BesselTransform.K (spectralOrder r) x) = BesselTransform.K (spectralOrder r) x := by
    rw [← BesselConnection.K_conj]
    rcases spectralOrder_conj r with h | h
    · rw [h]
    · rw [h, BesselConnection.K_neg_order]
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im he
    simp only [Complex.conj_im] at hi
    change 0 = (BesselTransform.K (spectralOrder r) x).im
    linarith

lemma KFirst_spectralOrder_real (r x : ℝ) :
    ((BesselConnection.firstDerivative (spectralOrder r) x).re : ℂ) =
      BesselConnection.firstDerivative (spectralOrder r) x := by
  have he : conj (BesselConnection.firstDerivative (spectralOrder r) x) =
      BesselConnection.firstDerivative (spectralOrder r) x := by
    rw [← BesselConnection.firstDerivative_conj]
    rcases spectralOrder_conj r with h | h
    · rw [h]
    · rw [h, BesselConnection.firstDerivative_neg_order]
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im he
    simp only [Complex.conj_im] at hi
    change 0 = (BesselConnection.firstDerivative (spectralOrder r) x).im
    linarith

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/KProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace Erdos287.KuznetsovRadial

open BesselTransform BesselConnection

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def profileOrderBound (p : C(KSpace, ℝ)) : ℝ := Real.sqrt (1 / 4 + ‖p‖)

lemma profileOrderBound_nonneg (p : C(KSpace, ℝ)) : 0 ≤ profileOrderBound p := Real.sqrt_nonneg _

lemma spectralOrder_re_bound (p : C(KSpace, ℝ)) (r : KSpace) :
    |(spectralOrder (p r)).re| ≤ profileOrderBound p := by
  simp only [spectralOrder, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hr := p.norm_coe_le_norm r
  rw [Real.norm_eq_abs] at hr
  linarith [neg_le_abs (p r)]

def orderCoshProfile (p : C(KSpace, ℝ)) (v : ℝ) : C(KSpace, ℝ) where
  toFun r := (Complex.cosh (spectralOrder (p r) * (v : ℂ))).re
  continuous_toFun := by
    exact Complex.continuous_re.comp (Complex.continuous_cosh.comp
      ((spectralOrder_continuous.comp p.continuous).mul continuous_const))

omit [CompactSpace KSpace] in
lemma orderCoshProfile_continuous (p : C(KSpace, ℝ)) : Continuous (orderCoshProfile p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : ℝ × KSpace =>
    (Complex.cosh (spectralOrder (p q.2) * (q.1 : ℂ))).re)
  exact Complex.continuous_re.comp (Complex.continuous_cosh.comp
    (((spectralOrder_continuous.comp p.continuous).comp continuous_snd).mul
      (Complex.continuous_ofReal.comp continuous_fst)))

lemma norm_orderCoshProfile_le (p : C(KSpace, ℝ)) {v : ℝ} (hv : 0 ≤ v) :
    ‖orderCoshProfile p v‖ ≤ Real.cosh (profileOrderBound p * v) := by
  apply (ContinuousMap.norm_le _ (Real.cosh_pos _).le).mpr
  intro r
  change ‖(Complex.cosh (spectralOrder (p r) * (v : ℂ))).re‖ ≤ _
  calc
    _ ≤ ‖Complex.cosh (spectralOrder (p r) * (v : ℂ))‖ := Complex.abs_re_le_norm _
    _ ≤ Real.cosh ((spectralOrder (p r) * (v : ℂ)).re) := norm_cosh_le_real_cosh _
    _ ≤ _ := by
      apply Real.cosh_le_cosh.mpr
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        abs_mul, abs_of_nonneg hv, abs_of_nonneg (mul_nonneg (profileOrderBound_nonneg p) hv)]
      exact mul_le_mul_of_nonneg_right (spectralOrder_re_bound p r) hv

def kProfileIntegrand (p : C(KSpace, ℝ)) (x v : ℝ) : C(KSpace, ℝ) :=
  Real.exp (-x * Real.cosh v) • orderCoshProfile p v

def kFirstProfileIntegrand (p : C(KSpace, ℝ)) (x v : ℝ) : C(KSpace, ℝ) :=
  (-Real.cosh v) • kProfileIntegrand p x v

def kSecondProfileIntegrand (p : C(KSpace, ℝ)) (x v : ℝ) : C(KSpace, ℝ) :=
  Real.cosh v ^ 2 • kProfileIntegrand p x v

omit [CompactSpace KSpace] in
lemma kProfileIntegrand_continuous (p : C(KSpace, ℝ)) (x : ℝ) : Continuous (kProfileIntegrand p x) :=
  ((continuous_const.mul Real.continuous_cosh).rexp).smul (orderCoshProfile_continuous p)

lemma kFirstProfileIntegrand_continuous (p : C(KSpace, ℝ)) (x : ℝ) :
    Continuous (kFirstProfileIntegrand p x) :=
  Real.continuous_cosh.neg.smul (kProfileIntegrand_continuous p x)

lemma kSecondProfileIntegrand_continuous (p : C(KSpace, ℝ)) (x : ℝ) :
    Continuous (kSecondProfileIntegrand p x) :=
  (Real.continuous_cosh.pow 2).smul (kProfileIntegrand_continuous p x)

lemma norm_kProfileIntegrand_le (p : C(KSpace, ℝ)) {a x v : ℝ} (hax : a ≤ x) (hv : 0 ≤ v) :
    ‖kProfileIntegrand p x v‖ ≤ SpectralKernel.integrand (profileOrderBound p) a v := by
  rw [kProfileIntegrand, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos v]))
    (norm_orderCoshProfile_le p hv) (norm_nonneg _) (Real.exp_pos _).le

lemma norm_kFirstProfileIntegrand_le (p : C(KSpace, ℝ)) {a x v : ℝ} (hax : a ≤ x) (hv : 0 ≤ v) :
    ‖kFirstProfileIntegrand p x v‖ ≤ SpectralKernel.integrand (profileOrderBound p + 1) a v := by
  rw [kFirstProfileIntegrand, norm_smul, norm_neg, Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hh := SpectralKernel.firstIntegrand_majorant (profileOrderBound_nonneg p) (le_refl a) hv
  have hmajor : Real.cosh v * SpectralKernel.integrand (profileOrderBound p) a v ≤
      SpectralKernel.integrand (profileOrderBound p + 1) a v := by
    simpa only [SpectralKernel.firstIntegrand, abs_mul, abs_neg,
      abs_of_pos (Real.cosh_pos v), abs_of_nonneg (SpectralKernel.integrand_nonneg _ _ _)] using hh
  exact (mul_le_mul_of_nonneg_left (norm_kProfileIntegrand_le p hax hv) (Real.cosh_pos _).le).trans hmajor

lemma norm_kSecondProfileIntegrand_le (p : C(KSpace, ℝ)) {a x v : ℝ} (hax : a ≤ x) (hv : 0 ≤ v) :
    ‖kSecondProfileIntegrand p x v‖ ≤ SpectralKernel.integrand (profileOrderBound p + 2) a v := by
  rw [kSecondProfileIntegrand, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hh := SpectralKernel.secondIntegrand_majorant (profileOrderBound_nonneg p) (le_refl a) hv
  have hmajor : Real.cosh v ^ 2 * SpectralKernel.integrand (profileOrderBound p) a v ≤
      SpectralKernel.integrand (profileOrderBound p + 2) a v := by
    simpa only [SpectralKernel.secondIntegrand, abs_mul, abs_pow,
      abs_of_pos (Real.cosh_pos v), abs_of_nonneg (SpectralKernel.integrand_nonneg _ _ _)] using hh
  exact (mul_le_mul_of_nonneg_left (norm_kProfileIntegrand_le p hax hv) (sq_nonneg _)).trans hmajor

lemma integrable_kProfileIntegrand (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (kProfileIntegrand p x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand (profileOrderBound p) hx).mono'
    (kProfileIntegrand_continuous p x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  exact norm_kProfileIntegrand_le p le_rfl hv

lemma integrable_kFirstProfileIntegrand (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (kFirstProfileIntegrand p x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand (profileOrderBound p + 1) hx).mono'
    (kFirstProfileIntegrand_continuous p x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  exact norm_kFirstProfileIntegrand_le p le_rfl hv

lemma integrable_kSecondProfileIntegrand (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (kSecondProfileIntegrand p x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand (profileOrderBound p + 2) hx).mono'
    (kSecondProfileIntegrand_continuous p x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  exact norm_kSecondProfileIntegrand_le p le_rfl hv

def kProfile (p : C(KSpace, ℝ)) (x : ℝ) : C(KSpace, ℝ) := ∫ v in Ici (0 : ℝ), kProfileIntegrand p x v

def kFirstProfile (p : C(KSpace, ℝ)) (x : ℝ) : C(KSpace, ℝ) := ∫ v in Ici (0 : ℝ), kFirstProfileIntegrand p x v

def kSecondProfile (p : C(KSpace, ℝ)) (x : ℝ) : C(KSpace, ℝ) := ∫ v in Ici (0 : ℝ), kSecondProfileIntegrand p x v

lemma kProfile_apply (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) (r : KSpace) :
    kProfile p x r = (BesselTransform.K (spectralOrder (p r)) x).re := by
  rw [kProfile, ContinuousMap.integral_apply (integrable_kProfileIntegrand p hx), BesselTransform.K]
  change _ = Complex.reCLM (∫ v in Ici (0 : ℝ), kIntegrand (spectralOrder (p r)) x v)
  rw [← Complex.reCLM.integral_comp_comm (integrable_kIntegrand (spectralOrder (p r)) hx)]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [kProfileIntegrand, orderCoshProfile, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
    smul_eq_mul, BesselTransform.kIntegrand, Complex.reCLM_apply, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma kFirstProfile_apply (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) (r : KSpace) :
    kFirstProfile p x r = (BesselConnection.firstDerivative (spectralOrder (p r)) x).re := by
  rw [kFirstProfile, ContinuousMap.integral_apply (integrable_kFirstProfileIntegrand p hx), firstDerivative]
  change _ = Complex.reCLM (∫ v in Ici (0 : ℝ), firstIntegrand (spectralOrder (p r)) x v)
  rw [← Complex.reCLM.integral_comp_comm (integrable_firstIntegrand (spectralOrder (p r)) hx)]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [kFirstProfileIntegrand, kProfileIntegrand, orderCoshProfile, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, smul_eq_mul, firstIntegrand, BesselTransform.kIntegrand, Complex.reCLM_apply,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    neg_zero, zero_mul, sub_zero]

lemma kSecondProfile_apply (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) (r : KSpace) :
    kSecondProfile p x r = (BesselConnection.secondDerivative (spectralOrder (p r)) x).re := by
  rw [kSecondProfile, ContinuousMap.integral_apply (integrable_kSecondProfileIntegrand p hx), secondDerivative]
  change _ = Complex.reCLM (∫ v in Ici (0 : ℝ), secondIntegrand (spectralOrder (p r)) x v)
  rw [← Complex.reCLM.integral_comp_comm (integrable_secondIntegrand (spectralOrder (p r)) hx)]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [kSecondProfileIntegrand, kProfileIntegrand, orderCoshProfile, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, smul_eq_mul, secondIntegrand, BesselTransform.kIntegrand, Complex.reCLM_apply,
    pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, add_zero]

lemma hasDerivAt_kProfileIntegrand (p : C(KSpace, ℝ)) (x v : ℝ) :
    HasDerivAt (fun x => kProfileIntegrand p x v) (kFirstProfileIntegrand p x v) x := by
  have hh := ((((hasDerivAt_id x).mul_const (Real.cosh v)).neg.exp).smul_const (orderCoshProfile p v))
  convert hh using 1
  · funext z
    simp only [kProfileIntegrand, Pi.neg_apply, id_eq, neg_mul]
  · simp only [kProfileIntegrand, kFirstProfileIntegrand, id_eq, Pi.neg_apply, one_mul, smul_smul]
    congr 1
    ring

lemma hasDerivAt_kFirstProfileIntegrand (p : C(KSpace, ℝ)) (x v : ℝ) :
    HasDerivAt (fun x => kFirstProfileIntegrand p x v) (kSecondProfileIntegrand p x v) x := by
  have hh := (hasDerivAt_kProfileIntegrand p x v).const_smul (-Real.cosh v)
  convert hh using 1
  · rfl
  · simp only [kFirstProfileIntegrand, kSecondProfileIntegrand, smul_smul, neg_mul_neg, pow_two]

theorem hasDerivAt_kProfile (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kProfile p) (kFirstProfile p x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ)))
    (F := fun x v => kProfileIntegrand p x v) (F' := fun x v => kFirstProfileIntegrand p x v)
    (bound := SpectralKernel.integrand (profileOrderBound p + 1) (x / 2)) hn
    (Eventually.of_forall (fun s => (kProfileIntegrand_continuous p s).aestronglyMeasurable))
    (integrable_kProfileIntegrand p hx) (kFirstProfileIntegrand_continuous p x).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv s hs
      exact norm_kFirstProfileIntegrand_le p hs.1 hv)
    (SpectralKernel.integrable_integrand (profileOrderBound p + 1) (by positivity))
    (Eventually.of_forall (fun v s _ => hasDerivAt_kProfileIntegrand p s v))
  exact hh.2

theorem hasDerivAt_kFirstProfile (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kFirstProfile p) (kSecondProfile p x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ)))
    (F := fun x v => kFirstProfileIntegrand p x v) (F' := fun x v => kSecondProfileIntegrand p x v)
    (bound := SpectralKernel.integrand (profileOrderBound p + 2) (x / 2)) hn
    (Eventually.of_forall (fun s => (kFirstProfileIntegrand_continuous p s).aestronglyMeasurable))
    (integrable_kFirstProfileIntegrand p hx) (kSecondProfileIntegrand_continuous p x).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv s hs
      exact norm_kSecondProfileIntegrand_le p hs.1 hv)
    (SpectralKernel.integrable_integrand (profileOrderBound p + 2) (by positivity))
    (Eventually.of_forall (fun v s _ => hasDerivAt_kFirstProfileIntegrand p s v))
  exact hh.2

lemma norm_kProfile_le (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    ‖kProfile p x‖ ≤ SpectralKernel.K (profileOrderBound p) x := by
  calc
    _ ≤ ∫ v in Ici (0 : ℝ), ‖kProfileIntegrand p x v‖ := norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae (integrable_kProfileIntegrand p hx).norm
      (SpectralKernel.integrable_integrand (profileOrderBound p) hx)
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
          exact norm_kProfileIntegrand_le p le_rfl hv)

lemma norm_kFirstProfile_le (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    ‖kFirstProfile p x‖ ≤ SpectralKernel.K (profileOrderBound p + 1) x := by
  calc
    _ ≤ ∫ v in Ici (0 : ℝ), ‖kFirstProfileIntegrand p x v‖ := norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae (integrable_kFirstProfileIntegrand p hx).norm
      (SpectralKernel.integrable_integrand (profileOrderBound p + 1) hx)
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
          exact norm_kFirstProfileIntegrand_le p le_rfl hv)

theorem kProfile_equation (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    (x ^ 2 : ℝ) • kSecondProfile p x + x • kFirstProfile p x -
      (ContinuousMap.const KSpace (x ^ 2 + 1 / 4) - p) * kProfile p x = 0 := by
  ext r
  simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.mul_apply, ContinuousMap.const_apply, ContinuousMap.zero_apply, smul_eq_mul,
    kProfile_apply p hx, kFirstProfile_apply p hx, kSecondProfile_apply p hx]
  have hh := K_bessel_equation (spectralOrder (p r)) hx
  rw [spectralOrder_sq] at hh
  have hcoeff : (x : ℂ) ^ 2 + ((1 / 4 - p r : ℝ) : ℂ) = ((x ^ 2 + 1 / 4 - p r : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcoeff, ← Complex.ofReal_pow] at hh
  have hre := congrArg Complex.re hh
  simpa only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] using hre

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/WhittakerProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def whittakerProfile (p : C(KSpace, ℝ)) (a y : ℝ) : C(KSpace, ℝ) :=
  y ^ (1 / 2 : ℝ) • kProfile p (a * y)

def whittakerFirstProfile (p : C(KSpace, ℝ)) (a y : ℝ) : C(KSpace, ℝ) :=
  y ^ (1 / 2 : ℝ) • ((1 / (2 * y) : ℝ) • kProfile p (a * y) + a • kFirstProfile p (a * y))

def whittakerSecondProfile (p : C(KSpace, ℝ)) (a y : ℝ) : C(KSpace, ℝ) :=
  y ^ (1 / 2 : ℝ) • ((-1 / (4 * y ^ 2) : ℝ) • kProfile p (a * y) +
    (a / y : ℝ) • kFirstProfile p (a * y) + a ^ 2 • kSecondProfile p (a * y))

lemma whittakerProfile_apply (p : C(KSpace, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) (r : KSpace) :
    whittakerProfile p a y r = Real.sqrt y * (BesselTransform.K (spectralOrder (p r)) (a * y)).re := by
  simp only [whittakerProfile, ContinuousMap.smul_apply, smul_eq_mul, kProfile_apply p (mul_pos ha hy),
    Real.sqrt_eq_rpow]

theorem hasDerivAt_whittakerProfile (p : C(KSpace, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (whittakerProfile p a) (whittakerFirstProfile p a y) y := by
  have hK := (hasDerivAt_kProfile p (mul_pos ha hy)).scomp y ((hasDerivAt_id y).const_mul a)
  have hh := (SpectralKernel.hasDerivAt_halfPower hy).smul hK
  change HasDerivAt (fun y => y ^ (1 / 2 : ℝ) • kProfile p (a * y)) _ y
  convert! hh using 1
  ext r
  simp only [whittakerFirstProfile, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Function.comp_apply, mul_one]
  ring

theorem hasDerivAt_whittakerFirstProfile (p : C(KSpace, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (whittakerFirstProfile p a) (whittakerSecondProfile p a y) y := by
  have hK := (hasDerivAt_kProfile p (mul_pos ha hy)).scomp y ((hasDerivAt_id y).const_mul a)
  have hD := (hasDerivAt_kFirstProfile p (mul_pos ha hy)).scomp y ((hasDerivAt_id y).const_mul a)
  have hQ := ((hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_id y).const_mul 2)
    (by positivity : 2 * y ≠ 0)).smul hK
  have hh := (SpectralKernel.hasDerivAt_halfPower hy).smul (hQ.add (hD.const_smul a))
  change HasDerivAt (fun y => y ^ (1 / 2 : ℝ) •
    ((1 / (2 * y) : ℝ) • kProfile p (a * y) + a • kFirstProfile p (a * y))) _ y
  convert! hh using 1
  ext r
  simp only [whittakerSecondProfile, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, Function.comp_apply,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Pi.div_apply, id_eq, mul_one]
  field_simp
  ring

theorem whittakerProfile_equation (p : C(KSpace, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    whittakerSecondProfile p a y = a ^ 2 • whittakerProfile p a y -
      (1 / y ^ 2 : ℝ) • (p * whittakerProfile p a y) := by
  ext r
  have hK := congrArg (fun f : C(KSpace, ℝ) => f r) (kProfile_equation p (mul_pos ha hy))
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.mul_apply, ContinuousMap.const_apply, ContinuousMap.zero_apply, smul_eq_mul] at hK ⊢
  simp only [whittakerProfile, whittakerSecondProfile, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  have hy0 : y ≠ 0 := hy.ne'
  field_simp
  simp only [mul_comm a y] at hK
  linear_combination 4 * hK

lemma norm_whittakerProfile_le (p : C(KSpace, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    ‖whittakerProfile p a y‖ ≤ SpectralKernel.whittaker (profileOrderBound p) a y := by
  rw [whittakerProfile, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
  exact mul_le_mul_of_nonneg_left (norm_kProfile_le p (mul_pos ha hy)) (Real.rpow_nonneg hy.le _)

lemma norm_whittakerFirstProfile_le (p : C(KSpace, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 1 ≤ y) :
    ‖whittakerFirstProfile p a y‖ ≤ SpectralKernel.whittaker (profileOrderBound p) a y +
      a * SpectralKernel.whittaker (profileOrderBound p + 1) a y := by
  have hy0 : 0 < y := by linarith
  have hq : 1 / (2 * y) ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < 2 * y)).mpr (by linarith)
  have hK := norm_kProfile_le p (mul_pos ha hy0)
  have hD := norm_kFirstProfile_le p (mul_pos ha hy0)
  rw [whittakerFirstProfile, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
  calc
    _ ≤ y ^ (1 / 2 : ℝ) * (‖(1 / (2 * y) : ℝ) • kProfile p (a * y)‖ +
        ‖a • kFirstProfile p (a * y)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg hy0.le _)
    _ = y ^ (1 / 2 : ℝ) * ((1 / (2 * y)) * ‖kProfile p (a * y)‖ +
        a * ‖kFirstProfile p (a * y)‖) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ha.le]
    _ ≤ y ^ (1 / 2 : ℝ) * (SpectralKernel.K (profileOrderBound p) (a * y) +
        a * SpectralKernel.K (profileOrderBound p + 1) (a * y)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hy0.le _)
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hq).trans hK)
        (mul_le_mul_of_nonneg_left hD ha.le)
    _ = _ := by unfold SpectralKernel.whittaker; ring

theorem tendsto_mul_norm_whittakerProfile (p : C(KSpace, ℝ)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y * ‖whittakerProfile p a y‖) atTop (𝓝 0) := by
  have hm : Tendsto (fun y : ℝ => y * SpectralKernel.whittaker (profileOrderBound p) a y)
      atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using SpectralKernel.tendsto_rpow_mul_whittaker (profileOrderBound p) 1 ha
  apply squeeze_zero' ?_ ?_ hm
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact mul_le_mul_of_nonneg_left (norm_whittakerProfile_le p ha (by linarith)) (by linarith)

theorem tendsto_mul_norm_whittakerFirstProfile (p : C(KSpace, ℝ)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y * ‖whittakerFirstProfile p a y‖) atTop (𝓝 0) := by
  have h0 : Tendsto (fun y : ℝ => y * SpectralKernel.whittaker (profileOrderBound p) a y)
      atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using SpectralKernel.tendsto_rpow_mul_whittaker (profileOrderBound p) 1 ha
  have h1 : Tendsto (fun y : ℝ => y * SpectralKernel.whittaker (profileOrderBound p + 1) a y)
      atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using SpectralKernel.tendsto_rpow_mul_whittaker (profileOrderBound p + 1) 1 ha
  have hm : Tendsto (fun y : ℝ => y * (SpectralKernel.whittaker (profileOrderBound p) a y +
      a * SpectralKernel.whittaker (profileOrderBound p + 1) a y)) atTop (𝓝 0) := by
    convert h0.add (h1.const_mul a) using 1
    · funext y
      ring
    · simp
  apply squeeze_zero' ?_ ?_ hm
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact mul_le_mul_of_nonneg_left (norm_whittakerFirstProfile_le p ha hy) (by linarith)

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/CauchyProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

open Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def radialBaseHeight (a : ℝ) : ℝ := 1 / (8 * a)

lemma radialBaseHeight_pos {a : ℝ} (ha : 0 < a) : 0 < radialBaseHeight a := by
  unfold radialBaseHeight
  positivity

lemma radialBaseHeight_argument {a : ℝ} (ha : 0 < a) : a * radialBaseHeight a = 1 / 8 := by
  unfold radialBaseHeight
  field_simp

def cauchyDenominatorProfile (p : C(KSpace, ℝ)) (a : ℝ) : C(KSpace, ℝ) :=
  whittakerProfile p a (radialBaseHeight a) ^ 2 + whittakerFirstProfile p a (radialBaseHeight a) ^ 2

theorem cauchyDenominatorProfile_pos (p : C(KSpace, ℝ)) {a : ℝ} (ha : 0 < a) (r : KSpace) :
    0 < cauchyDenominatorProfile p a r := by
  let y := radialBaseHeight a
  have hy : 0 < y := radialBaseHeight_pos ha
  have hay : a * y = 1 / 8 := radialBaseHeight_argument ha
  have hpow : 0 < y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hy _
  have hx : (0 : ℝ) < 1 / 8 := by norm_num
  by_contra hpos
  have hden : (whittakerProfile p a y r) ^ 2 + (whittakerFirstProfile p a y r) ^ 2 ≤ 0 := by
    simpa only [cauchyDenominatorProfile, ContinuousMap.add_apply, ContinuousMap.pow_apply, y] using not_lt.mp hpos
  have hw : whittakerProfile p a y r = 0 := by nlinarith [sq_nonneg (whittakerFirstProfile p a y r)]
  have hwp : whittakerFirstProfile p a y r = 0 := by nlinarith [sq_nonneg (whittakerProfile p a y r)]
  have hk : kProfile p (1 / 8) r = 0 := by
    change y ^ (1 / 2 : ℝ) * kProfile p (a * y) r = 0 at hw
    rw [hay] at hw
    exact (mul_eq_zero.mp hw).resolve_left hpow.ne'
  have hkp : kFirstProfile p (1 / 8) r = 0 := by
    change y ^ (1 / 2 : ℝ) * ((1 / (2 * y)) * kProfile p (a * y) r + a * kFirstProfile p (a * y) r) = 0 at hwp
    rw [hay, hk, mul_zero, zero_add] at hwp
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hwp).resolve_left hpow.ne')).resolve_left ha.ne'
  rcases le_total (p r) (1 / 4) with hr | hr
  · have hKpos : 0 < (BesselTransform.K (spectralOrder (p r)) (1 / 8)).re := by
      rw [spectralOrder_of_le hr, BesselTransform.K_ofReal]
      exact SpectralKernel.K_pos _ hx
    rw [← kProfile_apply p hx r, hk] at hKpos
    exact (lt_irrefl 0) hKpos
  · have hν : spectralOrder (p r) ∈ BesselConnection.orderStrip := by
      rw [spectralOrder_of_ge hr]
      simp only [BesselConnection.orderStrip, Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero]
      norm_num
    have hK : BesselTransform.K (spectralOrder (p r)) (1 / 8) = 0 := by
      rw [← K_spectralOrder_real, ← kProfile_apply p hx r, hk, Complex.ofReal_zero]
    have hKp : BesselConnection.firstDerivative (spectralOrder (p r)) (1 / 8) = 0 := by
      rw [← KFirst_spectralOrder_real, ← kFirstProfile_apply p hx r, hkp, Complex.ofReal_zero]
    have hW := BesselConnection.wronskian_K_I hν hx (by norm_num : (1 / 8 : ℝ) < 1 / 4)
    simp only [BesselConnection.wronskian, hK, hKp, zero_mul, sub_self, mul_zero] at hW
    norm_num at hW

def cauchyInverseProfile (p : C(KSpace, ℝ)) (a : ℝ) (ha : 0 < a) : C(KSpace, ℝ) where
  toFun r := (cauchyDenominatorProfile p a r)⁻¹
  continuous_toFun := (cauchyDenominatorProfile p a).continuous.inv₀
    (fun r => (cauchyDenominatorProfile_pos p ha r).ne')

lemma cauchyInverse_mul_denominator (p : C(KSpace, ℝ)) (a : ℝ) (ha : 0 < a) :
    cauchyInverseProfile p a ha * cauchyDenominatorProfile p a = 1 := by
  ext r
  exact inv_mul_cancel₀ (cauchyDenominatorProfile_pos p ha r).ne'

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/KOperator.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def operatorCoordinate (M : H →L[ℂ] H) : C(spectrum ℝ M, ℝ) :=
  (ContinuousMap.id ℝ).restrict (spectrum ℝ M)

def physicalKOperator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a y : ℝ) : H →L[ℂ] H :=
  cfcHom (R := ℝ) hM (whittakerProfile (operatorCoordinate M) a y)

def physicalKFirstOperator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a y : ℝ) : H →L[ℂ] H :=
  cfcHom (R := ℝ) hM (whittakerFirstProfile (operatorCoordinate M) a y)

def physicalKSecondOperator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a y : ℝ) : H →L[ℂ] H :=
  cfcHom (R := ℝ) hM (whittakerSecondProfile (operatorCoordinate M) a y)

theorem physicalKOperator_hasDerivAt (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (physicalKOperator M hM a) (physicalKFirstOperator M hM a y) y :=
  (cfcL (R := ℝ) hM).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_whittakerProfile (operatorCoordinate M) ha hy)

theorem physicalKFirstOperator_hasDerivAt (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (physicalKFirstOperator M hM a) (physicalKSecondOperator M hM a y) y :=
  (cfcL (R := ℝ) hM).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_whittakerFirstProfile (operatorCoordinate M) ha hy)

theorem physicalKOperator_equation (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    physicalKSecondOperator M hM a y = a ^ 2 • physicalKOperator M hM a y -
      (1 / y ^ 2 : ℝ) • (M * physicalKOperator M hM a y) := by
  unfold physicalKSecondOperator physicalKOperator
  rw [whittakerProfile_equation (operatorCoordinate M) ha hy, map_sub, map_smul, map_smul, map_mul]
  rw [show cfcHom (R := ℝ) hM (operatorCoordinate M) = M from cfcHom_id hM]

lemma physicalKOperator_commute (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a y : ℝ) :
    Commute M (physicalKOperator M hM a y) := by
  have hh : cfcHom (R := ℝ) hM (operatorCoordinate M) * cfcHom (R := ℝ) hM (whittakerProfile (operatorCoordinate M) a y) =
      cfcHom (R := ℝ) hM (whittakerProfile (operatorCoordinate M) a y) * cfcHom (R := ℝ) hM (operatorCoordinate M) := by
    rw [← map_mul, ← map_mul, mul_comm]
  rw [commute_iff_eq]
  simpa only [operatorCoordinate, cfcHom_id, physicalKOperator] using hh

theorem physicalKOperator_decay (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y * ‖physicalKOperator M hM a y‖) atTop (𝓝 0) := by
  have hn (y : ℝ) : ‖physicalKOperator M hM a y‖ =
      ‖whittakerProfile (operatorCoordinate M) a y‖ :=
    norm_cfcHom M _ hM
  simp_rw [hn]
  exact tendsto_mul_norm_whittakerProfile (operatorCoordinate M) ha

theorem physicalKFirstOperator_decay (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y * ‖physicalKFirstOperator M hM a y‖) atTop (𝓝 0) := by
  have hn (y : ℝ) : ‖physicalKFirstOperator M hM a y‖ =
      ‖whittakerFirstProfile (operatorCoordinate M) a y‖ :=
    norm_cfcHom M _ hM
  simp_rw [hn]
  exact tendsto_mul_norm_whittakerFirstProfile (operatorCoordinate M) ha

omit [CompleteSpace H] in

lemma hasDerivAt_complexOperator_apply {F : ℝ → H →L[ℂ] H} {F' : H →L[ℂ] H}
    {u : ℝ → H} {u' : H} {y : ℝ} (hF : HasDerivAt F F' y) (hu : HasDerivAt u u' y) :
    HasDerivAt (fun t => F t (u t)) (F' (u y) + F y u') y := by
  have hh := (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).hasFDerivAt.comp_hasDerivAt y hF
  exact hh.clm_apply hu

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/OperatorWronskian.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

open Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def operatorKWronskian (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a : ℝ)
    (V Vp : ℝ → H) (y : ℝ) : H :=
  physicalKOperator M hM a y (Vp y) - physicalKFirstOperator M hM a y (V y)

lemma operatorKWronskian_hasDerivAt_zero (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a y : ℝ} (ha : 0 < a) (hy : 0 < y) {V Vp : ℝ → H}
    (hV : HasDerivAt V (Vp y) y)
    (hVp : HasDerivAt Vp (a ^ 2 • V y - (1 / y ^ 2 : ℝ) • M (V y)) y) :
    HasDerivAt (operatorKWronskian M hM a V Vp) 0 y := by
  have hh := (hasDerivAt_complexOperator_apply (physicalKOperator_hasDerivAt M hM ha hy) hVp).sub
    (hasDerivAt_complexOperator_apply (physicalKFirstOperator_hasDerivAt M hM ha hy) hV)
  convert hh using 1
  · rfl
  · have hcomm := congrArg (fun S : H →L[ℂ] H => S (V y)) (physicalKOperator_commute M hM a y).eq
    change M (physicalKOperator M hM a y (V y)) = physicalKOperator M hM a y (M (V y)) at hcomm
    rw [physicalKOperator_equation M hM ha hy]
    simp only [sub_apply, smul_apply, mul_apply_eq_comp, map_sub,
      ContinuousLinearMap.map_smul_of_tower, hcomm]
    abel

lemma operatorKWronskian_constant (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) {V Vp : ℝ → H}
    (hV : ∀ y, 0 < y → HasDerivAt V (Vp y) y)
    (hVp : ∀ y, 0 < y → HasDerivAt Vp (a ^ 2 • V y - (1 / y ^ 2 : ℝ) • M (V y)) y) :
    ∃ W : H, ∀ y, 0 < y → operatorKWronskian M hM a V Vp y = W := by
  have hd (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :=
    operatorKWronskian_hasDerivAt_zero M hM ha hy (hV y hy) (hVp y hy)
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv)

lemma operatorKWronskian_tendsto_zero (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) {V Vp : ℝ → H} {D : ℝ} (_hD : 0 ≤ D)
    (hpoly : ∀ᶠ y : ℝ in atTop, ‖V y‖ ≤ D * y ∧ ‖Vp y‖ ≤ D * y) :
    Tendsto (operatorKWronskian M hM a V Vp) atTop (𝓝 0) := by
  have hbound : ∀ᶠ y : ℝ in atTop, ‖operatorKWronskian M hM a V Vp y‖ ≤
      D * (y * ‖physicalKOperator M hM a y‖ + y * ‖physicalKFirstOperator M hM a y‖) := by
    filter_upwards [hpoly] with y hy
    calc
      _ ≤ ‖physicalKOperator M hM a y (Vp y)‖ + ‖physicalKFirstOperator M hM a y (V y)‖ := norm_sub_le _ _
      _ ≤ ‖physicalKOperator M hM a y‖ * ‖Vp y‖ + ‖physicalKFirstOperator M hM a y‖ * ‖V y‖ :=
        (add_le_add) (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ ‖physicalKOperator M hM a y‖ * (D * y) + ‖physicalKFirstOperator M hM a y‖ * (D * y) :=
        (add_le_add) (mul_le_mul_of_nonneg_left hy.2 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hy.1 (norm_nonneg _))
      _ = _ := by ring
  have hm : Tendsto (fun y : ℝ => D * (y * ‖physicalKOperator M hM a y‖ +
      y * ‖physicalKFirstOperator M hM a y‖)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using
      ((physicalKOperator_decay M hM ha).add (physicalKFirstOperator_decay M hM ha)).const_mul D
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound hm

theorem operatorKWronskian_eq_zero (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) {V Vp : ℝ → H}
    (hV : ∀ y, 0 < y → HasDerivAt V (Vp y) y)
    (hVp : ∀ y, 0 < y → HasDerivAt Vp (a ^ 2 • V y - (1 / y ^ 2 : ℝ) • M (V y)) y)
    {D : ℝ} (hD : 0 ≤ D)
    (hpoly : ∀ᶠ y : ℝ in atTop, ‖V y‖ ≤ D * y ∧ ‖Vp y‖ ≤ D * y) :
    ∀ y, 0 < y → physicalKOperator M hM a y (Vp y) = physicalKFirstOperator M hM a y (V y) := by
  obtain ⟨W, hW⟩ := operatorKWronskian_constant M hM ha hV hVp
  have ht := operatorKWronskian_tendsto_zero M hM ha hD hpoly
  have he : operatorKWronskian M hM a V Vp =ᶠ[atTop] (fun _ => W) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact hW y hy
  have hW0 : W = 0 := tendsto_nhds_unique tendsto_const_nhds (ht.congr' he)
  intro y hy
  have hh := hW y hy
  rw [hW0] at hh
  exact sub_eq_zero.mp hh

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/CauchyFactorization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

open Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma cfcHom_commute_profiles (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (f g : C(spectrum ℝ M, ℝ)) : Commute (cfcHom (R := ℝ) hM f) (cfcHom (R := ℝ) hM g) := by
  rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm]

omit [CompleteSpace H] in

lemma reconstruct_cauchy_data (J F G : H →L[ℂ] H)
    (hJF : Commute J F) (hJG : Commute J G) (hFG : Commute F G)
    (hinv : J * (F * F + G * G) = 1) (u v : H) (hW : F v = G u) :
    F (J (F u + G v)) = u ∧ G (J (F u + G v)) = v := by
  have hFJ (w : H) : F (J w) = J (F w) :=
    congrArg (fun S : H →L[ℂ] H => S w) hJF.eq.symm
  have hGJ (w : H) : G (J w) = J (G w) :=
    congrArg (fun S : H →L[ℂ] H => S w) hJG.eq.symm
  have hFG' (w : H) : F (G w) = G (F w) :=
    congrArg (fun S : H →L[ℂ] H => S w) hFG.eq
  constructor
  · calc
      _ = J (F (F u) + F (G v)) := by rw [hFJ, map_add]
      _ = J ((F * F + G * G) u) := by
        rw [hFG', hW]
        rfl
      _ = (J * (F * F + G * G)) u := rfl
      _ = u := by rw [hinv]; rfl
  · calc
      _ = J (G (F u) + G (G v)) := by rw [hGJ, map_add]
      _ = J ((F * F + G * G) v) := by
        rw [← hFG', ← hW]
        rfl
      _ = (J * (F * F + G * G)) v := rfl
      _ = v := by rw [hinv]; rfl

def radialCoefficient (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a : ℝ) (ha : 0 < a)
    (u v : H) : H :=
  cfcHom (R := ℝ) hM (cauchyInverseProfile (operatorCoordinate M) a ha)
    (physicalKOperator M hM a (radialBaseHeight a) u +
      physicalKFirstOperator M hM a (radialBaseHeight a) v)

lemma radialCoefficient_initial (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) (u v : H)
    (hW : physicalKOperator M hM a (radialBaseHeight a) v =
      physicalKFirstOperator M hM a (radialBaseHeight a) u) :
    physicalKOperator M hM a (radialBaseHeight a) (radialCoefficient M hM a ha u v) = u ∧
      physicalKFirstOperator M hM a (radialBaseHeight a) (radialCoefficient M hM a ha u v) = v := by
  have hinv := congrArg (cfcHom (R := ℝ) hM)
    (cauchyInverse_mul_denominator (operatorCoordinate M) a ha)
  simp only [map_mul, cauchyDenominatorProfile, map_add, pow_two, map_one] at hinv
  exact reconstruct_cauchy_data _ _ _
    (cfcHom_commute_profiles M hM _ _) (cfcHom_commute_profiles M hM _ _)
    (cfcHom_commute_profiles M hM _ _) hinv u v hW

omit [CompleteSpace H] in
lemma radialPotential_continuousOn (M : H →L[ℂ] H) (a : ℝ) :
    ContinuousOn (fun y : ℝ => ((a ^ 2 : ℝ) • ContinuousLinearMap.id ℂ H -
      (1 / y ^ 2 : ℝ) • M).restrictScalars ℝ) (Ioi 0) := by
  have hquot : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Ioi 0) :=
    (continuousOn_const (c := (1 : ℝ))).div (g := fun y : ℝ => y ^ 2) (continuous_id.pow 2).continuousOn
      (fun y (hy : y ∈ Ioi (0 : ℝ)) => pow_ne_zero _ (ne_of_gt hy))
  exact (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).continuous.comp_continuousOn
    (continuousOn_const.sub (hquot.smul continuousOn_const))

theorem eq_physicalKOperator_of_linear_growth (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) {V Vp : ℝ → H}
    (hV : ∀ y, 0 < y → HasDerivAt V (Vp y) y)
    (hVp : ∀ y, 0 < y → HasDerivAt Vp (a ^ 2 • V y - (1 / y ^ 2 : ℝ) • M (V y)) y)
    {D : ℝ} (hD : 0 ≤ D)
    (hpoly : ∀ᶠ y : ℝ in atTop, ‖V y‖ ≤ D * y ∧ ‖Vp y‖ ≤ D * y) :
    ∀ y, 0 < y →
      V y = physicalKOperator M hM a y
          (radialCoefficient M hM a ha (V (radialBaseHeight a)) (Vp (radialBaseHeight a))) ∧
      Vp y = physicalKFirstOperator M hM a y
          (radialCoefficient M hM a ha (V (radialBaseHeight a)) (Vp (radialBaseHeight a))) := by
  let ρ := radialCoefficient M hM a ha (V (radialBaseHeight a)) (Vp (radialBaseHeight a))
  have hW := operatorKWronskian_eq_zero M hM ha hV hVp hD hpoly
  have hinitial := radialCoefficient_initial M hM ha (V (radialBaseHeight a)) (Vp (radialBaseHeight a))
    (hW (radialBaseHeight a) (radialBaseHeight_pos ha))
  have hK (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun y => physicalKOperator M hM a y ρ) (physicalKFirstOperator M hM a y ρ) y := by
    have hh := hasDerivAt_complexOperator_apply (physicalKOperator_hasDerivAt M hM ha hy)
      (hasDerivAt_const y ρ)
    simpa only [map_zero, add_zero] using hh
  have hKp (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun y => physicalKFirstOperator M hM a y ρ)
        (a ^ 2 • physicalKOperator M hM a y ρ - (1 / y ^ 2 : ℝ) • M (physicalKOperator M hM a y ρ)) y := by
    have hh := hasDerivAt_complexOperator_apply (physicalKFirstOperator_hasDerivAt M hM ha hy)
      (hasDerivAt_const y ρ)
    rw [map_zero, add_zero, physicalKOperator_equation M hM ha hy] at hh
    exact hh
  exact VectorODE.eq_of_initial_data (radialPotential_continuousOn M a) hV hVp hK hKp
    (radialBaseHeight_pos ha) hinitial.1.symm hinitial.2.symm

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/BandFactorization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

def bandLaplacian {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  surfaceBorelCalculus hN (spectralBandMoment T)

lemma bandLaplacian_isSelfAdjoint {N : ℕ} (hN : 0 < N) (T : ℝ) : IsSelfAdjoint (bandLaplacian hN T) :=
  boundedBorelCalculus_isSelfAdjoint _ _ _

def bandFourierFrequency (n : ℤ) : ℝ := 2 * Real.pi * (n.natAbs : ℝ)

lemma bandFourierFrequency_pos {n : ℤ} (hn : n ≠ 0) : 0 < bandFourierFrequency n := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  unfold bandFourierFrequency
  positivity

lemma bandFourierFrequency_sq (n : ℤ) : (2 * Real.pi * (n : ℝ)) ^ 2 = bandFourierFrequency n ^ 2 := by
  simp only [bandFourierFrequency, mul_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]

def bandRadialCoefficient {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0) :
    Lp ℂ 2 (quotientArea N) :=
  radialCoefficient (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (bandFourierFrequency n) (bandFourierFrequency_pos hn)
    (bandRadialVector hN T n (radialBaseHeight (bandFourierFrequency n)))
    (bandRadialDerivativeVector hN T n (radialBaseHeight (bandFourierFrequency n)))

theorem bandRadialVector_K_factorization {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0)
    {y : ℝ} (hy : 0 < y) :
    bandRadialVector hN T n y =
      physicalKOperator (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandFourierFrequency n) y (bandRadialCoefficient hN T n hn) ∧
    bandRadialDerivativeVector hN T n y =
      physicalKFirstOperator (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandFourierFrequency n) y (bandRadialCoefficient hN T n hn) := by
  have hV (y : ℝ) (hy : 0 < y) : HasDerivAt (bandRadialVector hN T n)
      (bandRadialDerivativeVector hN T n y) y := bandRadialVector_hasDerivAt hN T n hy
  have hVp (y : ℝ) (hy : 0 < y) :
      HasDerivAt (bandRadialDerivativeVector hN T n)
        (bandFourierFrequency n ^ 2 • bandRadialVector hN T n y -
          (1 / y ^ 2 : ℝ) • bandLaplacian hN T (bandRadialVector hN T n y)) y := by
    simpa only [bandFourierFrequency_sq n, bandLaplacian] using
      bandRadialDerivativeVector_hasDerivAt hN T n hy
  have hpoly : ∀ᶠ y : ℝ in atTop,
      ‖bandRadialVector hN T n y‖ ≤ bandRadialGrowthConstant n T * y ∧
      ‖bandRadialDerivativeVector hN T n y‖ ≤ bandRadialGrowthConstant n T * y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact bandRadialVectors_linear_growth hN T n hy
  exact eq_physicalKOperator_of_linear_growth (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (bandFourierFrequency_pos hn) hV hVp (by unfold bandRadialGrowthConstant; positivity) hpoly y hy

lemma bandLaplacian_commute_projection {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Commute (bandLaplacian hN T) (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc) := by
  have hEP : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc * bandLaplacian hN T =
      bandLaplacian hN T := by
    apply ContinuousLinearMap.ext
    intro u
    exact surface_band_firstMoment_projection hN T u
  have hPE := congrArg star hEP
  simp only [star_mul, (bandLaplacian_isSelfAdjoint hN T).star_eq,
    (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.star_eq] at hPE
  rw [commute_iff_eq]
  exact hPE.trans hEP.symm

lemma radialCoefficient_fixed_of_commuting {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (P : H →L[ℂ] H) (hMP : Commute M P) {a : ℝ} (ha : 0 < a)
    (u v : H) (hu : P u = u) (hv : P v = v) :
    P (radialCoefficient M hM a ha u v) = radialCoefficient M hM a ha u v := by
  have hcomm (f : C(spectrum ℝ M, ℝ)) (w : H) :
      P (cfcHom (R := ℝ) hM f w) = cfcHom (R := ℝ) hM f (P w) :=
    congrArg (fun S : H →L[ℂ] H => S w) (hM.commute_cfcHom hM hMP f).eq.symm
  unfold radialCoefficient physicalKOperator physicalKFirstOperator
  rw [hcomm, map_add, hcomm, hcomm, hu, hv]

theorem bandRadialCoefficient_projection {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialCoefficient hN T n hn) =
      bandRadialCoefficient hN T n hn := by
  exact radialCoefficient_fixed_of_commuting _ _ _ (bandLaplacian_commute_projection hN T)
    (bandFourierFrequency_pos hn) _ _
    (bandRadialVector_projection hN T n (radialBaseHeight_pos (bandFourierFrequency_pos hn)))
    (bandRadialDerivativeVector_projection hN T n (radialBaseHeight_pos (bandFourierFrequency_pos hn)))

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/BesselConnection/GammaExpansion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open BesselTransform BesselSeries

theorem K_eq_gamma_expansion {ν : ℂ} (hν : ν ∈ orderStrip)
    (hSin : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {x : ℝ}
    (hx : 0 < x) (hx' : x < 1 / 4) :
    K ν x = Complex.Gamma ν / 2 * ((x : ℂ) / 2) ^ (-ν) *
        (1 + remainder (((x : ℂ) / 2) ^ 2) (-ν)) +
      Complex.Gamma (-ν) / 2 * ((x : ℂ) / 2) ^ ν *
        (1 + remainder (((x : ℂ) / 2) ^ 2) ν) := by
  have hΓm : Complex.Gamma (1 - ν) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.sub_re, Complex.one_re]; linarith [hν.2])
  have hΓp : Complex.Gamma (ν + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith [hν.1])
  have hcm : ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν))) /
      Complex.Gamma (1 - ν) = Complex.Gamma ν / 2 := by
    have hc : (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)) =
        (Complex.Gamma ν * Complex.Gamma (1 - ν)) / 2 := by
      rw [Complex.Gamma_mul_Gamma_one_sub]
      ring
    rw [hc]
    field_simp
  have hcp : ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν))) /
      Complex.Gamma (ν + 1) = -Complex.Gamma (-ν) / 2 := by
    have hc : (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)) =
        -(Complex.Gamma (-ν) * Complex.Gamma (ν + 1)) / 2 := by
      have hr := Complex.Gamma_mul_Gamma_one_sub (-ν)
      simp only [sub_neg_eq_add, add_comm 1 ν, mul_neg, Complex.sin_neg, div_neg] at hr
      rw [hr]
      ring
    rw [hc]
    field_simp
  rw [K_eq_I_connection hν hSin hx hx',
    I_eq_prefactor_mul_remainder (z := -ν) (by simp only [Complex.neg_re]; linarith [hν.2]),
    I_eq_prefactor_mul_remainder (z := ν) hν.1.le]
  simp only [neg_add_eq_sub]
  calc
    _ = (((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν))) / Complex.Gamma (1 - ν)) *
        ((x : ℂ) / 2) ^ (-ν) * (1 + remainder (((x : ℂ) / 2) ^ 2) (-ν)) -
      (((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν))) / Complex.Gamma (ν + 1)) *
        ((x : ℂ) / 2) ^ ν * (1 + remainder (((x : ℂ) / 2) ^ 2) ν) := by ring
    _ = _ := by rw [hcm, hcp]; ring

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/ImaginaryRemainder.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open BesselSeries
open scoped BigOperators

lemma norm_term_le_exp_coefficient {ν : ℂ} (hν : 0 ≤ ν.re) (w : ℂ) (n : ℕ) :
    ‖term w ν n‖ ≤ ‖w‖ ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfac : 1 ≤ ‖(n : ℂ) + 1 + ν‖ := by
      have h := Complex.re_le_norm ((n : ℂ) + 1 + ν)
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      push_cast
      rfl
    have hdiv : ‖w / (n + 1) / ((n : ℂ) + 1 + ν)‖ ≤ ‖w‖ / ((n : ℝ) + 1) := by
      rw [norm_div, norm_div, hn]
      exact div_le_self (by positivity) hfac
    rw [term_succ, norm_mul]
    calc
      _ ≤ (‖w‖ ^ n / (n.factorial : ℝ)) * (‖w‖ / ((n : ℝ) + 1)) :=
        mul_le_mul ih hdiv (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        field_simp

theorem norm_remainder_le_exp_sub_one {ν : ℂ} (hν : 0 ≤ ν.re) (w : ℂ) :
    ‖remainder w ν‖ ≤ Real.exp ‖w‖ - 1 := by
  have hν' : -(1 / 2 : ℝ) ≤ ν.re := by linarith
  have hs := Real.summable_pow_div_factorial ‖w‖
  have ht := hs.comp_injective (fun _ _ h => Nat.succ.inj h)
  have hn := (summable_norm_term_all hν' w).comp_injective (fun _ _ h => Nat.succ.inj h)
  have he : (∑' n : ℕ, ‖w‖ ^ n / (n.factorial : ℝ)) = Real.exp ‖w‖ := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have he' : (∑' n : ℕ, ‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) = Real.exp ‖w‖ - 1 := by
    have h := hs.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, one_div] at h
    rw [he] at h
    linarith
  calc
    _ ≤ ∑' n : ℕ, ‖term w ν (n + 1)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, ‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ) :=
      hn.tsum_le_tsum (fun n => norm_term_le_exp_coefficient hν w (n + 1)) ht
    _ = _ := he'

theorem norm_imaginary_remainder_le (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖remainder (((x : ℂ) / 2) ^ 2) ((t : ℂ) * Complex.I)‖ ≤ Real.exp (x ^ 2 / 4) - 1 := by
  have h := norm_remainder_le_exp_sub_one (ν := (t : ℂ) * Complex.I) (by simp) (((x : ℂ) / 2) ^ 2)
  rw [BesselSeries.norm_square_argument hx] at h
  exact h

theorem norm_imaginary_remainder_lt {t x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 60) :
    ‖remainder (((x : ℂ) / 2) ^ 2) ((t : ℂ) * Complex.I)‖ < 1 / 10000 := by
  have hq : x ^ 2 / 4 ≤ (1 / 14400 : ℝ) := by nlinarith
  have hq0 : 0 ≤ x ^ 2 / 4 := by positivity
  have hq1 : x ^ 2 / 4 < 1 := by linarith
  have he := Real.exp_bound_div_one_sub_of_interval hq0 hq1
  have hf : 1 / (1 - x ^ 2 / 4) < 1 + (1 / 10000 : ℝ) := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 - x ^ 2 / 4)).mpr
    nlinarith
  exact (norm_imaginary_remainder_le t hx).trans_lt (by linarith)

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection.lean (github.com/Galuisss/erdos-287-lean) ; modified
section

end

-- Source: Erdos287/BesselConnection/ProbeGammaKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open BesselConnection BesselTransform BesselSeries
open scoped ComplexConjugate

def highArgument (v : ℝ) : ℝ := 2 * Real.pi / 1000 * Real.exp v
def highCoefficientMinus (t : ℝ) : ℂ :=
  Complex.Gamma ((t : ℂ) * Complex.I) / 2 *
    ((Real.pi / 1000 : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I))
def highCoefficientPlus (t : ℝ) : ℂ :=
  Complex.Gamma (-((t : ℂ) * Complex.I)) / 2 *
    ((Real.pi / 1000 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)
def highLeading (t v : ℝ) : ℂ :=
  highCoefficientMinus t * logPhase (-t) v + highCoefficientPlus t * logPhase t v

lemma cpow_exp_imag (t v : ℝ) :
    (Real.exp v : ℂ) ^ ((t : ℂ) * Complex.I) = logPhase t v := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero v)),
    ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
  unfold logPhase
  congr 1
  push_cast
  ring

lemma cpow_highArgument (t v : ℝ) :
    ((highArgument v : ℂ) / 2) ^ ((t : ℂ) * Complex.I) =
      ((Real.pi / 1000 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) * logPhase t v := by
  have he : (highArgument v : ℂ) / 2 = ((Real.pi / 1000 : ℝ) : ℂ) * (Real.exp v : ℂ) := by
    unfold highArgument
    push_cast
    ring
  rw [he, Complex.mul_cpow_ofReal_nonneg (by positivity) (Real.exp_pos v).le, cpow_exp_imag]

lemma norm_Gamma_neg_imag (t : ℝ) :
    ‖Complex.Gamma (-((t : ℂ) * Complex.I))‖ = ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ := by
  have hc : conj ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by simp
  rw [← hc, Complex.Gamma_conj, Complex.norm_conj]

lemma norm_highCoefficientMinus (t : ℝ) :
    ‖highCoefficientMinus t‖ = ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 := by
  rw [highCoefficientMinus, norm_mul, norm_div,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < Real.pi / 1000)]
  simp

lemma norm_highCoefficientPlus (t : ℝ) :
    ‖highCoefficientPlus t‖ = ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 := by
  rw [highCoefficientPlus, norm_mul, norm_div,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < Real.pi / 1000),
    norm_Gamma_neg_imag]
  simp

lemma highArgument_pos (v : ℝ) : 0 < highArgument v := by unfold highArgument; positivity

lemma highArgument_le {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) (Real.log 2)) :
    highArgument v ≤ 1 / 60 := by
  have he : Real.exp v ≤ 2 := by
    have h := Real.exp_le_exp.mpr hv.2
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  have hp := mul_le_mul_of_nonneg_right Real.pi_le_four (Real.exp_pos v).le
  unfold highArgument
  nlinarith

theorem norm_highKernel_sub_leading_le {t : ℝ} (ht : t ≠ 0) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) (Real.log 2)) :
    ‖K ((t : ℂ) * Complex.I) (highArgument v) - highLeading t v‖ ≤
      ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 10000 := by
  have hstrip : (t : ℂ) * Complex.I ∈ orderStrip := by norm_num [orderStrip]
  have hx := highArgument_pos v
  have hx' := highArgument_le hv
  have hm : ‖remainder (((highArgument v : ℂ) / 2) ^ 2)
      (-((t : ℂ) * Complex.I))‖ ≤ 1 / 10000 := by
    have h := norm_imaginary_remainder_lt (t := -t) hx.le hx'
    simpa only [Complex.ofReal_neg, neg_mul] using h.le
  have hp := (norm_imaginary_remainder_lt (t := t) hx.le hx').le
  have he := K_eq_gamma_expansion hstrip (sin_pi_imag_ne_zero ht) hx
    (show highArgument v < 1 / 4 by linarith)
  have he' : K ((t : ℂ) * Complex.I) (highArgument v) - highLeading t v =
      highCoefficientMinus t * logPhase (-t) v *
        remainder (((highArgument v : ℂ) / 2) ^ 2) (-((t : ℂ) * Complex.I)) +
      highCoefficientPlus t * logPhase t v *
        remainder (((highArgument v : ℂ) / 2) ^ 2) ((t : ℂ) * Complex.I) := by
    rw [he, show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by simp,
      cpow_highArgument, cpow_highArgument]
    unfold highLeading highCoefficientMinus highCoefficientPlus
    push_cast
    ring
  rw [he']
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_highCoefficientMinus, norm_highCoefficientPlus,
    norm_logPhase, norm_logPhase, mul_one]
  have hG := norm_nonneg (Complex.Gamma ((t : ℂ) * Complex.I))
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 by positivity),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 by positivity)]

end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/BesselConnection/ProbeAverage.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter BesselConnection BesselTransform
open scoped Topology

def highFrequencyAverage (t tstar : ℝ) : ℂ :=
  ∫ v in Icc (0 : ℝ) (Real.log 2),
    (logProbe v : ℂ) * logPhase tstar v * K ((t : ℂ) * Complex.I) (highArgument v)

def highLeadingAverage (t tstar : ℝ) : ℂ :=
  ∫ v in Icc (0 : ℝ) (Real.log 2),
    (logProbe v : ℂ) * logPhase tstar v * highLeading t v

lemma logPhase_mul (k l v : ℝ) : logPhase k v * logPhase l v = logPhase (k + l) v := by
  unfold logPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma continuous_highLeading (t : ℝ) : Continuous (highLeading t) :=
  ((continuous_logPhase (-t)).const_mul _).add ((continuous_logPhase t).const_mul _)

lemma continuous_highKernel (t : ℝ) :
    Continuous (fun v => K ((t : ℂ) * Complex.I) (highArgument v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply (BesselConnection.hasDerivAt_K _ (highArgument_pos v)).continuousAt.comp
  unfold highArgument
  fun_prop

lemma integrable_highLeadingAverage (t tstar : ℝ) :
    IntegrableOn (fun v => (logProbe v : ℂ) * logPhase tstar v * highLeading t v)
      (Icc 0 (Real.log 2)) :=
  (((Complex.continuous_ofReal.comp continuous_logProbe).mul (continuous_logPhase tstar)).mul
    (continuous_highLeading t)).continuousOn.integrableOn_compact isCompact_Icc

lemma integrable_highFrequencyAverage (t tstar : ℝ) :
    IntegrableOn (fun v => (logProbe v : ℂ) * logPhase tstar v *
      K ((t : ℂ) * Complex.I) (highArgument v)) (Icc 0 (Real.log 2)) :=
  (((Complex.continuous_ofReal.comp continuous_logProbe).mul (continuous_logPhase tstar)).mul
    (continuous_highKernel t)).continuousOn.integrableOn_compact isCompact_Icc

lemma highLeadingAverage_eq (t tstar : ℝ) :
    highLeadingAverage t tstar =
      highCoefficientMinus t * probeFourier (tstar - t) +
        highCoefficientPlus t * probeFourier (tstar + t) := by
  unfold highLeadingAverage
  calc
    _ = ∫ v in Icc (0 : ℝ) (Real.log 2),
        highCoefficientMinus t * ((logProbe v : ℂ) * logPhase (tstar - t) v) +
          highCoefficientPlus t * ((logProbe v : ℂ) * logPhase (tstar + t) v) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro v _
      calc
        _ = highCoefficientMinus t * ((logProbe v : ℂ) * (logPhase tstar v * logPhase (-t) v)) +
            highCoefficientPlus t * ((logProbe v : ℂ) * (logPhase tstar v * logPhase t v)) := by
          unfold highLeading
          ring
        _ = _ := by rw [logPhase_mul, logPhase_mul, ← sub_eq_add_neg]
    _ = _ := by
      rw [integral_add ((integrable_logProbe_phase (tstar - t)).const_mul _)
        ((integrable_logProbe_phase (tstar + t)).const_mul _), integral_const_mul, integral_const_mul]
      rfl

lemma norm_highAverage_sub_leading_le {t : ℝ} (ht : t ≠ 0) (tstar : ℝ) :
    ‖highFrequencyAverage t tstar - highLeadingAverage t tstar‖ ≤
      ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 10000 := by
  have he : highFrequencyAverage t tstar - highLeadingAverage t tstar =
      ∫ v in Icc (0 : ℝ) (Real.log 2), (logProbe v : ℂ) * logPhase tstar v *
        (K ((t : ℂ) * Complex.I) (highArgument v) - highLeading t v) := by
    rw [highFrequencyAverage, highLeadingAverage,
      ← integral_sub (integrable_highFrequencyAverage t tstar) (integrable_highLeadingAverage t tstar)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro v _
    ring
  have hb : IntegrableOn (fun v => logProbe v * (‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 10000))
      (Icc 0 (Real.log 2)) :=
    (continuous_logProbe.mul_const _).continuousOn.integrableOn_compact isCompact_Icc
  have hm : (∫ v in Icc (0 : ℝ) (Real.log 2),
      logProbe v * (‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 10000)) =
      ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 10000 := by
    rw [integral_mul_const, integral_logProbe, one_mul]
  rw [he, ← hm]
  apply norm_integral_le_of_norm_le hb
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  rw [norm_mul, norm_mul, norm_logPhase, mul_one, Complex.norm_of_nonneg (logProbe_nonneg v)]
  exact mul_le_mul_of_nonneg_left (norm_highKernel_sub_leading_le ht hv) (logProbe_nonneg v)

theorem highFrequencyAverage_lower {t tstar : ℝ} (ht : 10 ≤ t) (hmatch : |tstar - t| ≤ 1 / 2) :
    (3 / 10 : ℝ) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ≤ ‖highFrequencyAverage t tstar‖ := by
  have ht0 : t ≠ 0 := by linarith
  have hfreq : (39 / 2 : ℝ) ≤ |tstar + t| := by
    have h := (abs_le.mp hmatch).1
    exact (by linarith : (39 / 2 : ℝ) ≤ tstar + t).trans (le_abs_self _)
  have hgood : (9 / 10 : ℝ) ≤ ‖probeFourier (tstar - t)‖ :=
    (probeFourier_re_matched hmatch).trans (Complex.re_le_norm _)
  have hbad := (norm_probeFourier_high_lt hfreq).le
  have hA : (9 / 20 : ℝ) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ≤
      ‖highCoefficientMinus t * probeFourier (tstar - t)‖ := by
    rw [norm_mul, norm_highCoefficientMinus]
    nlinarith [mul_le_mul_of_nonneg_left hgood
      (show 0 ≤ ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 by positivity)]
  have hB : ‖highCoefficientPlus t * probeFourier (tstar + t)‖ ≤
      (1 / 10 : ℝ) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ := by
    rw [norm_mul, norm_highCoefficientPlus]
    nlinarith [mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 by positivity)]
  have htriangle : ‖highCoefficientMinus t * probeFourier (tstar - t)‖ ≤
      ‖highLeadingAverage t tstar‖ + ‖highCoefficientPlus t * probeFourier (tstar + t)‖ := by
    rw [highLeadingAverage_eq]
    have h := norm_sub_le
      (highCoefficientMinus t * probeFourier (tstar - t) + highCoefficientPlus t * probeFourier (tstar + t))
      (highCoefficientPlus t * probeFourier (tstar + t))
    simpa only [add_sub_cancel_right] using h
  have herror := norm_highAverage_sub_leading_le ht0 tstar
  have htri2 : ‖highLeadingAverage t tstar‖ ≤ ‖highFrequencyAverage t tstar‖ +
      ‖highFrequencyAverage t tstar - highLeadingAverage t tstar‖ := by
    calc
      _ = ‖highFrequencyAverage t tstar -
          (highFrequencyAverage t tstar - highLeadingAverage t tstar)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  nlinarith [norm_nonneg (Complex.Gamma ((t : ℂ) * Complex.I))]

end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/KuznetsovRadial/WatsonProduct.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

private def pkb992ff_sumDiff (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![v 0 + v 1, v 0 - v 1]

private lemma pkb992ff_sumDiff_measurable : Measurable pkb992ff_sumDiff := by
  unfold pkb992ff_sumDiff
  fun_prop

private lemma pkb992ff_sumDiff_map : Measure.map pkb992ff_sumDiff volume = (1 / 2 : ℝ≥0∞) • volume := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  have hA : A.det = -2 := by norm_num [A, Matrix.det_fin_two]
  have hL : Matrix.toLin' A = pkb992ff_sumDiff := by
    ext v i
    fin_cases i <;> simp [A, pkb992ff_sumDiff, Matrix.toLin'_apply, Matrix.mulVec,
      Matrix.vecHead, Matrix.vecTail, sub_eq_add_neg]
  rw [← hL, Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hA]; norm_num), hA]
  norm_num [ENNReal.ofReal_div_of_pos]

private lemma pkb992ff_integral_sumDiff {f : (Fin 2 → ℝ) → ℂ} (hf : Continuous f) :
    (∫ v, f (pkb992ff_sumDiff v)) = (1 / 2 : ℝ) • ∫ v, f v := by
  rw [← integral_map pkb992ff_sumDiff_measurable.aemeasurable hf.aestronglyMeasurable,
    pkb992ff_sumDiff_map, integral_smul_measure]
  norm_num

private lemma pkb992ff_integrable_sumDiff {f : (Fin 2 → ℝ) → ℂ} (hf : Integrable f) :
    Integrable (fun v => f (pkb992ff_sumDiff v)) := by
  have h : Integrable f (Measure.map pkb992ff_sumDiff volume) := by
    rw [pkb992ff_sumDiff_map]
    exact hf.smul_measure (by norm_num)
  exact h.comp_measurable pkb992ff_sumDiff_measurable

private lemma pkb992ff_wholeIntegrand_sumDiff (ν : ℂ) (x r s : ℝ) :
    BesselConnection.wholeIntegrand ν x (r + s) *
        BesselConnection.wholeIntegrand ν x (r - s) =
      BesselConnection.wholeIntegrand (2 * ν) (2 * x * Real.cosh s) r := by
  unfold BesselConnection.wholeIntegrand
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul]
  rw [show Real.exp (-x * Real.cosh (r + s)) * Real.exp (-x * Real.cosh (r - s)) =
      Real.exp (-(2 * x * Real.cosh s) * Real.cosh r) by
    rw [← Real.exp_add, Real.cosh_add, Real.cosh_sub]
    congr 1
    ring]
  push_cast
  rw [show Complex.exp (ν * ((r : ℂ) + s)) * Complex.exp (ν * ((r : ℂ) - s)) =
      Complex.exp (2 * ν * (r : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]

private lemma pkb992ff_integrable_doubledKernel (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ =>
      BesselConnection.wholeIntegrand (2 * ν) (2 * x * Real.cosh p.2) p.1) := by
  let f : (Fin 2 → ℝ) → ℂ := fun v =>
    BesselConnection.wholeIntegrand ν x (v 0) *
      BesselConnection.wholeIntegrand ν x (v 1)
  have hf : Integrable f := by
    exact (volume_preserving_finTwoArrow ℝ).integrable_comp_of_integrable
      ((BesselConnection.integrable_wholeIntegrand ν hx).mul_prod
        (BesselConnection.integrable_wholeIntegrand ν hx))
  have hcomp : Integrable ((fun p : ℝ × ℝ =>
      BesselConnection.wholeIntegrand (2 * ν) (2 * x * Real.cosh p.2) p.1) ∘
        MeasurableEquiv.finTwoArrow) := by
    convert! pkb992ff_integrable_sumDiff hf using 1
    ext v
    exact (pkb992ff_wholeIntegrand_sumDiff ν x (v 0) (v 1)).symm
  exact ((volume_preserving_finTwoArrow ℝ).integrable_comp_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding).mp hcomp

theorem integrable_K_double_cosh (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun s : ℝ => BesselTransform.K (2 * ν) (2 * x * Real.cosh s)) := by
  have h := (pkb992ff_integrable_doubledKernel ν hx).integral_prod_right
  have heq (s : ℝ) : (∫ r : ℝ,
      BesselConnection.wholeIntegrand (2 * ν) (2 * x * Real.cosh s) r) =
        2 * BesselTransform.K (2 * ν) (2 * x * Real.cosh s) :=
    BesselConnection.integral_wholeIntegrand _ (by positivity)
  simp_rw [heq] at h
  simpa using h.const_mul (1 / 2 : ℂ)

theorem K_mul_self_eq_integral_double_cosh (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    BesselTransform.K ν x * BesselTransform.K ν x =
      ∫ s : ℝ, BesselTransform.K (2 * ν) (2 * x * Real.cosh s) := by
  let f : (Fin 2 → ℝ) → ℂ := fun v =>
    BesselConnection.wholeIntegrand ν x (v 0) *
      BesselConnection.wholeIntegrand ν x (v 1)
  have hf : Continuous f := by unfold f BesselConnection.wholeIntegrand; fun_prop
  have hsum := pkb992ff_integral_sumDiff hf
  have hleft : (∫ v, f (pkb992ff_sumDiff v)) =
      2 * ∫ s : ℝ, BesselTransform.K (2 * ν) (2 * x * Real.cosh s) := by
    have heq : (fun v => f (pkb992ff_sumDiff v)) =
        (fun p : ℝ × ℝ => BesselConnection.wholeIntegrand (2 * ν)
          (2 * x * Real.cosh p.2) p.1) ∘ MeasurableEquiv.finTwoArrow := by
      ext v
      exact pkb992ff_wholeIntegrand_sumDiff ν x (v 0) (v 1)
    rw [heq]
    simp only [Function.comp_def]
    rw [(volume_preserving_finTwoArrow ℝ).integral_comp'
      (fun p : ℝ × ℝ => BesselConnection.wholeIntegrand (2 * ν)
        (2 * x * Real.cosh p.2) p.1)]
    rw [Measure.volume_eq_prod, integral_prod_symm _ (pkb992ff_integrable_doubledKernel ν hx)]
    dsimp only
    have heq (s : ℝ) : (∫ r : ℝ,
        BesselConnection.wholeIntegrand (2 * ν) (2 * x * Real.cosh s) r) =
          2 * BesselTransform.K (2 * ν) (2 * x * Real.cosh s) :=
      BesselConnection.integral_wholeIntegrand _ (by positivity)
    simp_rw [heq]
    exact integral_const_mul _ _
  have hright : (∫ v, f v) = 4 * (BesselTransform.K ν x * BesselTransform.K ν x) := by
    change (∫ v, ((fun p : ℝ × ℝ => BesselConnection.wholeIntegrand ν x p.1 *
      BesselConnection.wholeIntegrand ν x p.2) ∘ MeasurableEquiv.finTwoArrow) v) = _
    simp only [Function.comp_def]
    rw [(volume_preserving_finTwoArrow ℝ).integral_comp'
      (fun p : ℝ × ℝ => BesselConnection.wholeIntegrand ν x p.1 *
        BesselConnection.wholeIntegrand ν x p.2),
      Measure.volume_eq_prod, integral_prod_mul,
      BesselConnection.integral_wholeIntegrand ν hx]
    ring
  rw [hleft, hright] at hsum
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hsum
  norm_num [smul_eq_mul] at hsum
  linear_combination -hsum / 2

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/WatsonBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

theorem realK_exponential_upper {c x : ℝ} (r : ℝ) (hc : 0 < c) (hcx : c ≤ x) :
    SpectralKernel.K r x ≤ Real.exp (-x / 2) * SpectralKernel.K r (c / 2) := by
  have hx : 0 < x := hc.trans_le hcx
  have hpoint (v : ℝ) : SpectralKernel.integrand r x v ≤
      Real.exp (-x / 2) * SpectralKernel.integrand r (c / 2) v := by
    have hm := mul_nonneg (sub_nonneg.mpr hcx) (sub_nonneg.mpr (Real.one_le_cosh v))
    have ha : -x * Real.cosh v ≤ -x / 2 + -(c / 2) * Real.cosh v := by
      nlinarith [Real.one_le_cosh v, mul_nonneg hx.le (sub_nonneg.mpr (Real.one_le_cosh v))]
    calc
      _ ≤ (Real.exp (-x / 2) * Real.exp (-(c / 2) * Real.cosh v)) *
          Real.cosh (r * v) := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (Real.cosh_pos _).le
      _ = _ := by unfold SpectralKernel.integrand; ring
  simpa only [integral_const_mul, SpectralKernel.K] using
    integral_mono (SpectralKernel.integrable_integrand r hx)
      ((SpectralKernel.integrable_integrand r (half_pos hc)).const_mul
        (Real.exp (-x / 2))) hpoint

lemma norm_secondDerivative_le_realK (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖BesselConnection.secondDerivative ν x‖ ≤ SpectralKernel.K (|ν.re| + 2) x := by
  calc
    _ ≤ ∫ v in Ici (0 : ℝ), ‖BesselConnection.secondIntegrand ν x v‖ :=
      norm_integral_le_integral_norm _
    _ ≤ SpectralKernel.K (|ν.re| + 2) x := by
      apply integral_mono_ae (BesselConnection.integrable_secondIntegrand ν hx).norm
        (SpectralKernel.integrable_integrand (|ν.re| + 2) hx)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
      exact BesselConnection.norm_secondIntegrand_le ν le_rfl hv

def watsonBoundConstant (ν : ℂ) (c : ℝ) : ℝ :=
  1 + SpectralKernel.K ν.re (c / 2) +
    SpectralKernel.K (|ν.re| + 1) (c / 2) +
    SpectralKernel.K (|ν.re| + 2) (c / 2)

lemma watsonBoundConstant_pos (ν : ℂ) {c : ℝ} (hc : 0 < c) :
    0 < watsonBoundConstant ν c := by
  unfold watsonBoundConstant
  linarith [SpectralKernel.K_pos ν.re (half_pos hc),
    SpectralKernel.K_pos (|ν.re| + 1) (half_pos hc),
    SpectralKernel.K_pos (|ν.re| + 2) (half_pos hc)]

theorem nAtiveK_cosh_uniform_bounds (ν : ℂ) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (u : ℝ) :
    ‖BesselTransform.K ν (d * Real.cosh u)‖ ≤
        watsonBoundConstant ν c * Real.exp (-(c / 2) * Real.cosh u) ∧
    ‖BesselConnection.firstDerivative ν (d * Real.cosh u)‖ ≤
        watsonBoundConstant ν c * Real.exp (-(c / 2) * Real.cosh u) ∧
    ‖BesselConnection.secondDerivative ν (d * Real.cosh u)‖ ≤
        watsonBoundConstant ν c * Real.exp (-(c / 2) * Real.cosh u) := by
  have hd : 0 < d := hc.trans_le hcd
  have hx : 0 < d * Real.cosh u := mul_pos hd (Real.cosh_pos u)
  have hcx : c ≤ d * Real.cosh u :=
    hcd.trans (le_mul_of_one_le_right hd.le (Real.one_le_cosh u))
  have he : Real.exp (-(d * Real.cosh u) / 2) ≤
      Real.exp (-(c / 2) * Real.cosh u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hcd (Real.cosh_pos u).le]
  have hp0 := (SpectralKernel.K_pos ν.re (half_pos hc)).le
  have hp1 := (SpectralKernel.K_pos (|ν.re| + 1) (half_pos hc)).le
  have hp2 := (SpectralKernel.K_pos (|ν.re| + 2) (half_pos hc)).le
  have h0 : SpectralKernel.K ν.re (c / 2) ≤ watsonBoundConstant ν c := by
    unfold watsonBoundConstant; linarith
  have h1 : SpectralKernel.K (|ν.re| + 1) (c / 2) ≤ watsonBoundConstant ν c := by
    unfold watsonBoundConstant; linarith
  have h2 : SpectralKernel.K (|ν.re| + 2) (c / 2) ≤ watsonBoundConstant ν c := by
    unfold watsonBoundConstant; linarith
  have hbound (r : ℝ) (hp : 0 ≤ SpectralKernel.K r (c / 2))
      (hr : SpectralKernel.K r (c / 2) ≤ watsonBoundConstant ν c) :
      SpectralKernel.K r (d * Real.cosh u) ≤
        watsonBoundConstant ν c * Real.exp (-(c / 2) * Real.cosh u) := by
    calc
      _ ≤ Real.exp (-(d * Real.cosh u) / 2) * SpectralKernel.K r (c / 2) :=
        realK_exponential_upper r hc hcx
      _ ≤ Real.exp (-(c / 2) * Real.cosh u) * watsonBoundConstant ν c :=
        mul_le_mul he hr hp (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  exact ⟨(BesselTransform.norm_K_le_realK ν hx).trans (hbound _ hp0 h0),
    (SpectralKernel.norm_complex_firstDerivative_le ν hx).trans (hbound _ hp1 h1),
    (norm_secondDerivative_le_realK ν hx).trans (hbound _ hp2 h2)⟩

def watsonEnvelope (c u : ℝ) : ℝ :=
  Real.cosh u ^ 2 * Real.exp (-(c / 2) * Real.cosh u)

lemma watsonEnvelope_pos {c : ℝ} (u : ℝ) : 0 < watsonEnvelope c u := by
  unfold watsonEnvelope
  positivity

theorem integrable_watsonEnvelope {c : ℝ} (hc : 0 < c) :
    Integrable (watsonEnvelope c) := by
  apply (BesselConnection.integrable_real_whole_majorant 2 (half_pos hc)).mono'
    (by unfold watsonEnvelope; fun_prop)
  apply Eventually.of_forall
  intro u
  rw [Real.norm_eq_abs, abs_of_pos (watsonEnvelope_pos u)]
  unfold watsonEnvelope SpectralKernel.integrand
  have h : Real.cosh u ^ 2 ≤ Real.cosh (2 * u) := by
    rw [two_mul, Real.cosh_add]
    nlinarith [sq_nonneg (Real.sinh u)]
  nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (-(c / 2) * Real.cosh u)).le]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KOrderFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/WatsonKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def watsonA (b t : ℝ) : ℝ := b * Real.exp t
def watsonC (b t : ℝ) : ℝ := 2 * b * Real.exp (t / 2)
def watsonArgument (b t u : ℝ) : ℝ := watsonC b t * Real.cosh u
def watsonPhase (b t u : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((watsonA b t - b) * Real.sinh u : ℝ) : ℂ))

def watsonKernel (ν : ℂ) (b t u : ℝ) : ℂ :=
  watsonPhase b t u * BesselTransform.K (2 * ν) (watsonArgument b t u)

def watsonFirstKernel (ν : ℂ) (b t u : ℝ) : ℂ :=
  watsonPhase b t u *
    (((watsonArgument b t u : ℝ) : ℂ) / 2 *
        BesselConnection.firstDerivative (2 * ν) (watsonArgument b t u) +
      Complex.I * (watsonA b t : ℂ) * (Real.sinh u : ℂ) *
        BesselTransform.K (2 * ν) (watsonArgument b t u))

def watsonSecondKernel (ν : ℂ) (b t u : ℝ) : ℂ :=
  watsonPhase b t u *
    (((watsonArgument b t u : ℝ) : ℂ) ^ 2 / 4 *
        BesselConnection.secondDerivative (2 * ν) (watsonArgument b t u) +
      (((watsonArgument b t u : ℝ) : ℂ) / 4 + Complex.I * (watsonA b t : ℂ) *
        (watsonArgument b t u : ℂ) * (Real.sinh u : ℂ)) *
        BesselConnection.firstDerivative (2 * ν) (watsonArgument b t u) +
      (Complex.I * (watsonA b t : ℂ) * (Real.sinh u : ℂ) -
        (watsonA b t : ℂ) ^ 2 * (Real.sinh u : ℂ) ^ 2) *
        BesselTransform.K (2 * ν) (watsonArgument b t u))

lemma hasDerivAt_watsonA (b t : ℝ) : HasDerivAt (watsonA b) (watsonA b t) t :=
  (Real.hasDerivAt_exp t).const_mul b

lemma hasDerivAt_watsonC (b t : ℝ) :
    HasDerivAt (watsonC b) (watsonC b t / 2) t := by
  convert! ((Real.hasDerivAt_exp (t / 2)).comp t ((hasDerivAt_id t).div_const 2)).const_mul
    (2 * b) using 1 <;> dsimp [watsonC] <;> ring

lemma hasDerivAt_watsonArgument (b t u : ℝ) :
    HasDerivAt (fun t => watsonArgument b t u) (watsonArgument b t u / 2) t := by
  convert! (hasDerivAt_watsonC b t).mul_const (Real.cosh u) using 1 <;>
    dsimp [watsonArgument] <;> ring

lemma hasDerivAt_watsonPhase (b t u : ℝ) :
    HasDerivAt (fun t => watsonPhase b t u)
      (watsonPhase b t u * (Complex.I * (watsonA b t : ℂ) * (Real.sinh u : ℂ))) t := by
  convert! (((((hasDerivAt_watsonA b t).sub_const b).mul_const
    (Real.sinh u)).ofReal_comp).const_mul Complex.I).cexp using 1 <;>
    simp only [watsonPhase, Complex.ofReal_mul] <;> ring

lemma norm_watsonPhase (b t u : ℝ) : ‖watsonPhase b t u‖ = 1 := by
  simp [watsonPhase, Complex.norm_exp]

theorem hasDerivAt_watsonKernel (ν : ℂ) {b : ℝ} (hb : 0 < b) (t u : ℝ) :
    HasDerivAt (fun t => watsonKernel ν b t u) (watsonFirstKernel ν b t u) t := by
  have hx : 0 < watsonArgument b t u := by
    unfold watsonArgument watsonC; positivity
  have hK := (BesselConnection.hasDerivAt_K (2 * ν) hx).scomp t
    (hasDerivAt_watsonArgument b t u)
  convert! (hasDerivAt_watsonPhase b t u).mul hK using 1
  simp only [watsonFirstKernel, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.real_smul, Function.comp_apply]
  ring

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_watsonFirstKernel (ν : ℂ) {b : ℝ} (hb : 0 < b) (t u : ℝ) :
    HasDerivAt (fun t => watsonFirstKernel ν b t u) (watsonSecondKernel ν b t u) t := by
  have hx : 0 < watsonArgument b t u := by
    unfold watsonArgument watsonC; positivity
  have hK := (BesselConnection.hasDerivAt_K (2 * ν) hx).scomp t
    (hasDerivAt_watsonArgument b t u)
  have hD := (BesselConnection.hasDerivAt_firstDerivative (2 * ν) hx).scomp t
    (hasDerivAt_watsonArgument b t u)
  have hw := ((hasDerivAt_watsonArgument b t u).ofReal_comp).div_const 2
  have ha := (((hasDerivAt_watsonA b t).ofReal_comp.const_mul Complex.I).mul_const
    (Real.sinh u : ℂ))
  convert! (hasDerivAt_watsonPhase b t u).mul ((hw.mul hD).add (ha.mul hK)) using 1
  simp only [watsonSecondKernel, watsonFirstKernel, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.real_smul, Function.comp_apply, Pi.add_apply, Pi.mul_apply]
  ring_nf
  simp only [Complex.I_sq, mul_neg_one]
  ring

lemma continuous_K_cosh (ν : ℂ) {d : ℝ} (hd : 0 < d) :
    Continuous (fun u : ℝ => BesselTransform.K ν (d * Real.cosh u)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact ContinuousAt.comp (f := fun v : ℝ => d * Real.cosh v) (x := u)
    (BesselConnection.hasDerivAt_K ν (mul_pos hd (Real.cosh_pos u))).continuousAt (by fun_prop)

lemma continuous_KFirst_cosh (ν : ℂ) {d : ℝ} (hd : 0 < d) :
    Continuous (fun u : ℝ => BesselConnection.firstDerivative ν (d * Real.cosh u)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact ContinuousAt.comp (f := fun v : ℝ => d * Real.cosh v) (x := u)
    (BesselConnection.hasDerivAt_firstDerivative ν
      (mul_pos hd (Real.cosh_pos u))).continuousAt (by fun_prop)

set_option maxHeartbeats 1000000 in
lemma continuous_KSecond_cosh (ν : ℂ) {d : ℝ} (hd : 0 < d) :
    Continuous (fun u : ℝ => BesselConnection.secondDerivative ν (d * Real.cosh u)) := by
  have heq (u : ℝ) : BesselConnection.secondDerivative ν (d * Real.cosh u) =
      ((((d * Real.cosh u : ℝ) : ℂ) ^ 2 + ν ^ 2) *
        BesselTransform.K ν (d * Real.cosh u) - ((d * Real.cosh u : ℝ) : ℂ) *
        BesselConnection.firstDerivative ν (d * Real.cosh u)) /
          ((d * Real.cosh u : ℝ) : ℂ) ^ 2 := by
    have hx := mul_pos hd (Real.cosh_pos u)
    have he := BesselConnection.K_bessel_equation ν hx
    apply (eq_div_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.ne'))).mpr
    linear_combination he
  simp_rw [heq]
  refine Continuous.div (f := fun u : ℝ => (((d * Real.cosh u : ℝ) : ℂ) ^ 2 + ν ^ 2) *
      BesselTransform.K ν (d * Real.cosh u) - ((d * Real.cosh u : ℝ) : ℂ) *
      BesselConnection.firstDerivative ν (d * Real.cosh u))
    (g := fun u : ℝ => ((d * Real.cosh u : ℝ) : ℂ) ^ 2) ?_ ?_ ?_
  · have hK := continuous_K_cosh ν hd
    have hD := continuous_KFirst_cosh ν hd
    fun_prop
  · fun_prop
  · intro u
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mul_pos hd (Real.cosh_pos u)).ne')

theorem continuous_watsonKernel (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Continuous (watsonKernel ν b t) := by
  have hK := continuous_K_cosh (2 * ν) (show 0 < watsonC b t by unfold watsonC; positivity)
  unfold watsonKernel watsonPhase watsonArgument
  fun_prop

theorem continuous_watsonFirstKernel (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Continuous (watsonFirstKernel ν b t) := by
  unfold watsonFirstKernel watsonArgument
  have hK := continuous_K_cosh (2 * ν) (show 0 < watsonC b t by unfold watsonC; positivity)
  have hD := continuous_KFirst_cosh (2 * ν) (show 0 < watsonC b t by unfold watsonC; positivity)
  unfold watsonPhase
  fun_prop

theorem continuous_watsonSecondKernel (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Continuous (watsonSecondKernel ν b t) := by
  unfold watsonSecondKernel watsonArgument
  have hK := continuous_K_cosh (2 * ν) (show 0 < watsonC b t by unfold watsonC; positivity)
  have hD := continuous_KFirst_cosh (2 * ν) (show 0 < watsonC b t by unfold watsonC; positivity)
  have hDD := continuous_KSecond_cosh (2 * ν) (show 0 < watsonC b t by unfold watsonC; positivity)
  unfold watsonPhase
  fun_prop

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/TauCetiPort/Smooth/ClassicalUniqueness.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare

noncomputable section

theorem horocycle_eq_of_fourier_eq {F G : UpperHalfPlane → ℂ} {y : ℝ} (hy : 0 < y)
    (hF : Continuous (fun x : ℝ => F (horocyclePoint x y hy)))
    (hG : Continuous (fun x : ℝ => G (horocyclePoint x y hy)))
    (hpF : ∀ (k : ℤ) z, F ((k : ℝ) +ᵥ z) = F z)
    (hpG : ∀ (k : ℤ) z, G ((k : ℝ) +ᵥ z) = G z)
    (he : ∀ n : ℤ, heightFourierCoefficient F n y = heightFourierCoefficient G n y) :
    ∀ x : ℝ, F (horocyclePoint x y hy) = G (horocyclePoint x y hy) := by
  let f : ℝ → ℂ := fun x => F (horocyclePoint x y hy)
  let g : ℝ → ℂ := fun x => G (horocyclePoint x y hy)
  have hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) 1)) := by
    apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
    exact (hF.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hg : MemLp g 2 (volume.restrict (Ico (0 : ℝ) 1)) := by
    apply (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mpr
    exact (hG.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hae : f =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] g := by
    apply SmoothBridge.ae_eq_of_fourierCoeffOn_eq hf hg
    intro n
    have h := he n
    rw [heightFourierCoefficient_eq_fourierCoeffOn, heightFourierCoefficient_eq_fourierCoeffOn] at h
    have heF : (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) = f := by
      funext x
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
      rfl
    have heG : (fun x : ℝ => G (UpperHalfPlane.ofComplex ⟨x, y⟩)) = g := by
      funext x
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
      rfl
    rwa [heF, heG] at h
  have heq := Measure.eqOn_Ico_of_ae_eq volume hae hF.continuousOn hG.continuousOn
  intro x
  have hpfx := hpF (Int.floor x) (horocyclePoint (Int.fract x) y hy)
  have hpgx := hpG (Int.floor x) (horocyclePoint (Int.fract x) y hy)
  rw [← horocyclePoint_add_int] at hpfx hpgx
  have hx : Int.fract x + (Int.floor x : ℝ) = x := by unfold Int.fract; ring
  rw [hx] at hpfx hpgx
  exact hpfx.trans ((heq ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).trans hpgx.symm)

end

end Erdos287.TauCetiPort.Smooth
end
end

