import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack25
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack28
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack35

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 40 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/DIWatsonTransform.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/DIGramSpectral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution
open scoped Topology ComplexConjugate

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def diKTransformProfile (p : C(KSpace, ℝ)) (g h : ℝ → ℂ) : C(KSpace, ℂ) :=
  nAtiveProbeProfile p g * star (nAtiveProbeProfile p h)

section Calculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem complexContinuousCalculus_gram (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (f g : C(spectrum ℝ M, ℂ)) (u v : H) :
    inner ℂ (complexContinuousCalculus M hM g u) (complexContinuousCalculus M hM f v) =
      inner ℂ u (complexContinuousCalculus M hM (f * star g) v) := by
  have hre : continuousRealPart (f * star g) =
      continuousRealPart g * continuousRealPart f + continuousImaginaryPart g * continuousImaginaryPart f := by
    ext r
    change (f r * conj (g r)).re = (g r).re * (f r).re + (g r).im * (f r).im
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have him : continuousImaginaryPart (f * star g) =
      continuousRealPart g * continuousImaginaryPart f - continuousImaginaryPart g * continuousRealPart f := by
    ext r
    change (f r * conj (g r)).im = (g r).re * (f r).im - (g r).im * (f r).re
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hmove (s : C(spectrum ℝ M, ℝ)) (w : H) :
      inner ℂ (cfcHom (R := ℝ) hM s u) w = inner ℂ u (cfcHom (R := ℝ) hM s w) :=
    (real_cfcHom_isSelfAdjoint M hM s).isSymmetric u w
  simp only [complexContinuousCalculus, hre, him, map_add, map_sub, map_mul,
    (add_apply), sub_apply, smul_apply, mul_apply_eq_comp,
    inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_I]
  simp_rw [hmove]
  ring_nf
  simp only [Complex.I_sq]
  ring

end Calculus

open MaassPoincare PoincareBound

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/DoubleHeight/NativeProfiles.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial SpectralProbe
open scoped Topology FourierTransform

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def logKProfile (p : C(KSpace, ℝ)) (u : ℝ) : C(KSpace, ℂ) :=
  complexifyProfile (kProfile p (Real.exp u))

lemma logKProfile_continuous (p : C(KSpace, ℝ)) : Continuous (logKProfile p) := by
  have hc : Continuous (fun u : ℝ => kProfile p (Real.exp u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (hasDerivAt_kProfile p (Real.exp_pos u)).continuousAt.comp (f := Real.exp) (x := u) Real.continuous_exp.continuousAt
  exact complexifyProfile.continuous.comp hc

lemma logKProfile_star (p : C(KSpace, ℝ)) (u : ℝ) : star (logKProfile p u) = logKProfile p u := by
  ext r
  simp only [logKProfile, ContinuousMap.star_apply, complexifyProfile_apply, Complex.star_def, Complex.conj_ofReal]

def nAtiveTensorProbe (χ : ℝ → ℝ) (t s : ℝ) : ℂ := positiveProbe χ t (2 * Real.pi * s)

lemma nAtiveTensorProbe_continuous {χ : ℝ → ℝ} (hc : Continuous χ) {A B : ℝ}
    (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) : Continuous (nAtiveTensorProbe χ t) :=
  (positiveProbe_continuous hc hχ t).comp (continuous_const.mul continuous_id)

lemma nAtiveTensorProbe_support {χ : ℝ → ℝ} {A B : ℝ}
    (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) {s : ℝ} (hs : nAtiveTensorProbe χ t s ≠ 0) :
    Real.exp A / (2 * Real.pi) ≤ s ∧ s ≤ Real.exp B / (2 * Real.pi) := by
  have hh := positiveProbe_support hχ t hs
  constructor
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
    simpa only [mul_comm] using hh.1
  · apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
    simpa only [mul_comm] using hh.2

lemma logKernelAverage_nAtiveProfile (p : C(KSpace, ℝ)) {χ : ℝ → ℝ} (hc : Continuous χ)
    (hcχ : HasCompactSupport χ) {A B : ℝ} (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) :
    logKernelAverage χ (logKProfile p) t = nAtiveProbeProfile p (nAtiveTensorProbe χ t) := by
  have hi := integrable_logProbe_kernel hc hcχ (logKProfile_continuous p) t
  ext r
  rw [logKernelAverage, ContinuousMap.integral_apply hi,
    nAtiveProbeProfile_apply p (nAtiveTensorProbe_continuous hc hχ t)
      (by positivity : 0 < Real.exp A / (2 * Real.pi)) (fun s hs => nAtiveTensorProbe_support hχ t hs) r]
  change (∫ u : ℝ, logProbe χ t u * (kProfile p (Real.exp u) r : ℂ)) = _
  simp_rw [kProfile_apply p (Real.exp_pos _)]
  calc
    _ = ∫ a in Ioi (0 : ℝ), (1 / a : ℝ) •
        (positiveProbe χ t a * ((BesselTransform.K (spectralOrder (p r)) a).re : ℂ)) := by
      symm
      calc
        _ = ∫ a in Ioi (0 : ℝ), a⁻¹ •
            (logProbe χ t (Real.log a) * ((BesselTransform.K (spectralOrder (p r)) (Real.exp (Real.log a))).re : ℂ)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro a ha
          dsimp only
          rw [positiveProbe, ite_eq_left (show 0 < a from ha), Real.exp_log (show 0 < a from ha), one_div]
        _ = _ := by
          convert! integral_comp_log_Ioi_zero (fun u : ℝ => logProbe χ t u *
            ((BesselTransform.K (spectralOrder (p r)) (Real.exp u)).re : ℂ)) using 1
    _ = _ := by
      exact (complex_logIntegral_dilate
        (fun a => positiveProbe χ t a * ((BesselTransform.K (spectralOrder (p r)) a).re : ℂ))
        (by positivity : (0 : ℝ) < 2 * Real.pi)).symm

lemma star_logKernelAverage (p : C(KSpace, ℝ)) (χ : ℝ → ℝ) (t : ℝ) :
    star (logKernelAverage χ (logKProfile p) t) = logKernelAverage χ (logKProfile p) (-t) := by
  have he := (starL' ℝ : C(KSpace, ℂ) ≃L[ℝ] C(KSpace, ℂ)).integral_comp_comm (μ := (volume : Measure ℝ))
    (fun u : ℝ => logProbe χ t u • logKProfile p u)
  change (∫ u : ℝ, star (logProbe χ t u • logKProfile p u)) = star (logKernelAverage χ (logKProfile p) t) at he
  rw [← he]
  unfold logKernelAverage
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun u => by dsimp only; rw [star_smul, star_logProbe, logKProfile_star])

def doubleLogKProfile (p : C(KSpace, ℝ)) (B : SchwartzMap Plane ℂ) : C(KSpace, ℂ) :=
  ∫ q : ℝ × ℝ, B !₂[q.1, q.2] • (logKProfile p q.1 * logKProfile p q.2)

set_option maxHeartbeats 1000000 in
theorem doubleLogKProfile_fourier (p : C(KSpace, ℝ)) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ C) (hsψ : ∀ v, ψ v ≠ 0 → D ≤ v ∧ v ≤ E)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1) :
    doubleLogKProfile p B = ∫ ξ : Plane, (𝓕 B) ξ •
      diKTransformProfile p (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)) := by
  have he := fourier_bilinear_tensor B hχ hψ hcχ hcψ hχone hψone
    (logKProfile_continuous p) (logKProfile_continuous p) (ContinuousLinearMap.mul ℂ C(KSpace, ℂ))
  simp only [ContinuousLinearMap.mul_apply'] at he
  unfold doubleLogKProfile
  rw [he]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ξ
  dsimp only
  congr 1
  have hstar := star_logKernelAverage p ψ (-ξ 1)
  rw [neg_neg] at hstar
  rw [← hstar, logKernelAverage_nAtiveProfile p hχ hcχ hsχ, logKernelAverage_nAtiveProfile p hψ hcψ hsψ]
  rfl

lemma integrable_doubleLogKProfile_fourier (p : C(KSpace, ℝ)) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ C) (hsψ : ∀ v, ψ v ≠ 0 → D ≤ v ∧ v ≤ E) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ •
      diKTransformProfile p (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1))) := by
  have hi := integrable_fourier_kernel_averages B hχ hψ hcχ hcψ (logKProfile_continuous p)
    (logKProfile_continuous p) (ContinuousLinearMap.mul ℂ C(KSpace, ℂ))
  have he : (fun ξ : Plane => (𝓕 B) ξ •
      (logKernelAverage χ (logKProfile p) (ξ 0) * logKernelAverage ψ (logKProfile p) (ξ 1))) =
      (fun ξ : Plane => (𝓕 B) ξ • diKTransformProfile p (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1))) := by
    funext ξ
    dsimp only
    congr 1
    have hstar := star_logKernelAverage p ψ (-ξ 1)
    rw [neg_neg] at hstar
    rw [← hstar, logKernelAverage_nAtiveProfile p hχ hcχ hsχ, logKernelAverage_nAtiveProfile p hψ hcψ hsψ]
    rfl
  rw [← he]
  exact hi

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/GeometricTensor.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial
open scoped FourierTransform ComplexConjugate


set_option maxHeartbeats 1600000 in
lemma nAtiveTensorProbe_norm (χ : ℝ → ℝ) (t s : ℝ) : ‖nAtiveTensorProbe χ t s‖ = ‖nAtiveTensorProbe χ 0 s‖ := by
  simp only [nAtiveTensorProbe, positiveProbe_norm]

set_option maxHeartbeats 1600000 in
lemma geometricProfileKernel_norm (g h : ℝ → ℂ) (α β x r s : ℝ) :
    ‖geometricProfileKernel g h α β x r s‖ =
      |1 / (r * Real.sqrt (1 + s ^ 2))| * ‖g r‖ * ‖h (x ^ 2 / (r * (1 + s ^ 2)))‖ := by
  simp only [geometricProfileKernel, norm_smul, norm_mul, Complex.norm_conj, Complex.norm_exp,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_self, sub_zero, add_zero, zero_add, Real.exp_zero, mul_one,
    Real.norm_eq_abs]
  norm_num <;> ring

set_option maxHeartbeats 1600000 in
lemma geometricTensor_kernel_norm (χ ψ : ℝ → ℝ) (ξ : Plane) (α β x r s : ℝ) :
    ‖geometricProfileKernel (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)) α β x r s‖ =
      ‖geometricProfileKernel (nAtiveTensorProbe χ 0) (nAtiveTensorProbe ψ 0) α β x r s‖ := by
  simp only [geometricProfileKernel_norm, nAtiveTensorProbe_norm]

set_option maxHeartbeats 1600000 in
lemma measurable_positiveProbe_comp {X : Type*} [MeasurableSpace X]
    {χ : ℝ → ℝ} (hχ : Measurable χ) {t a : X → ℝ} (ht : Measurable t) (ha : Measurable a) :
    Measurable (fun x => positiveProbe χ (t x) (a x)) := by
  unfold positiveProbe logProbe
  apply Measurable.ite (measurableSet_lt measurable_const ha)
  · fun_prop
  · exact measurable_const

set_option maxHeartbeats 1600000 in
lemma integrable_geometricTensor (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ r, χ r ≠ 0 → A ≤ r ∧ r ≤ C) (hsψ : ∀ r, ψ r ≠ 0 → D ≤ r ∧ r ≤ E)
    (α β x : ℝ) :
    Integrable (fun p : Plane × (ℝ × ℝ) => (𝓕 B) p.1 *
      geometricProfileKernel (nAtiveTensorProbe χ (p.1 0)) (nAtiveTensorProbe ψ (-p.1 1)) α β (x / (4 * Real.pi)) p.2.1 p.2.2)
      ((volume : Measure Plane).prod (volume : Measure (ℝ × ℝ))) := by
  have hbase : Integrable (fun p : ℝ × ℝ =>
      geometricProfileKernel (nAtiveTensorProbe χ 0) (nAtiveTensorProbe ψ 0) α β (x / (4 * Real.pi)) p.1 p.2) :=
    integrable_geometricProfileKernel (nAtiveTensorProbe_continuous hχ hsχ 0) (nAtiveTensorProbe_continuous hψ hsψ 0)
      (by positivity : 0 < Real.exp A / (2 * Real.pi)) (by positivity : 0 < Real.exp D / (2 * Real.pi))
      (fun s hs => nAtiveTensorProbe_support hsχ 0 hs) (fun s hs => nAtiveTensorProbe_support hsψ 0 hs)
  have hF : Integrable (fun ξ : Plane => ‖(𝓕 B) ξ‖) (volume : Measure Plane) := (𝓕 B).integrable.norm
  have hm := hF.mul_prod hbase.norm
  have hmeas : Measurable (fun p : Plane × (ℝ × ℝ) => (𝓕 B) p.1 *
      geometricProfileKernel (nAtiveTensorProbe χ (p.1 0)) (nAtiveTensorProbe ψ (-p.1 1)) α β (x / (4 * Real.pi)) p.2.1 p.2.2) := by
    have hpχ : ∀ {t a : Plane × (ℝ × ℝ) → ℝ}, Measurable t → Measurable a →
        Measurable (fun p => positiveProbe χ (t p) (a p)) :=
      fun ht ha => measurable_positiveProbe_comp hχ.measurable ht ha
    have hpψ : ∀ {t a : Plane × (ℝ × ℝ) → ℝ}, Measurable t → Measurable a →
        Measurable (fun p => positiveProbe ψ (t p) (a p)) :=
      fun ht ha => measurable_positiveProbe_comp hψ.measurable ht ha
    unfold geometricProfileKernel nAtiveTensorProbe
    fun_prop
  apply hm.mono' hmeas.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by rw [norm_mul, geometricTensor_kernel_norm])

set_option maxHeartbeats 1600000 in
lemma diGeometricProfile_integral_pair {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ r, g r ≠ 0 → l ≤ r ∧ r ≤ U) (hhcut : ∀ z, h z ≠ 0 → k ≤ z ∧ z ≤ V) (α β x : ℝ) :
    diGeometricProfile g h α β x =
      ∫ p : ℝ × ℝ, geometricProfileKernel g h α β (x / (4 * Real.pi)) p.1 p.2 := by
  have hi := integrable_geometricProfileKernel hg hh hl hk hgcut hhcut (α := α) (β := β) (x := x / (4 * Real.pi))
  have hz (r : ℝ) (hr : ¬0 < r) : g r = 0 := by
    by_contra hn
    have hs := (hgcut r hn).1
    linarith
  change (∫ r in Ioi (0 : ℝ), ∫ s : ℝ, geometricProfileKernel g h α β (x / (4 * Real.pi)) r s) = _
  calc
    _ = ∫ r : ℝ, (Ioi (0 : ℝ)).indicator (fun r => ∫ s : ℝ, geometricProfileKernel g h α β (x / (4 * Real.pi)) r s) r :=
      (integral_indicator measurableSet_Ioi).symm
    _ = ∫ r : ℝ, ∫ s : ℝ, geometricProfileKernel g h α β (x / (4 * Real.pi)) r s := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro r
      dsimp only
      by_cases hr : 0 < r
      · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
      · simp only [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr), geometricProfileKernel, hz r hr, zero_mul, smul_zero, integral_zero]
    _ = _ := by
      rw [Measure.volume_eq_prod] at hi ⊢
      exact (integral_prod _ hi).symm

set_option maxHeartbeats 1600000 in
def doubleGeometricKernel (B : SchwartzMap Plane ℂ) (α β x : ℝ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 then
    (1 / (p.1 * Real.sqrt (1 + p.2 ^ 2)) : ℝ) •
      (B !₂[Real.log (2 * Real.pi * p.1),
        Real.log (2 * Real.pi * ((x / (4 * Real.pi)) ^ 2 / (p.1 * (1 + p.2 ^ 2))))] *
        Complex.exp ((2 * Real.pi * Complex.I) *
          (((p.2 * (α * p.1 + β * ((x / (4 * Real.pi)) ^ 2 / (p.1 * (1 + p.2 ^ 2))))) : ℝ) : ℂ)))
  else 0

set_option maxHeartbeats 1600000 in
def doubleGeometricProfile (B : SchwartzMap Plane ℂ) (α β x : ℝ) : ℂ := ∫ p : ℝ × ℝ, doubleGeometricKernel B α β x p

set_option maxHeartbeats 1600000 in
lemma doubleGeometricKernel_fourier (B : SchwartzMap Plane ℂ) (χ ψ : ℝ → ℝ)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1)
    (α β : ℝ) {x : ℝ} (hx : 0 < x) (p : ℝ × ℝ) :
    doubleGeometricKernel B α β x p = ∫ ξ : Plane, (𝓕 B) ξ *
      geometricProfileKernel (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)) α β (x / (4 * Real.pi)) p.1 p.2 := by
  by_cases hr : 0 < p.1
  · have ha : 0 < 2 * Real.pi * p.1 := by positivity
    have hb : 0 < 2 * Real.pi * ((x / (4 * Real.pi)) ^ 2 / (p.1 * (1 + p.2 ^ 2))) := by positivity
    have he := physical_fourier_tensor_decomposition B χ ψ hχone hψone ha hb
    rw [doubleGeometricKernel, ite_eq_left hr, he, ← integral_mul_const, ← integral_smul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ξ
    dsimp only
    simp only [geometricProfileKernel, nAtiveTensorProbe, Complex.real_smul, Complex.star_def]
    ring
  · have hz (ξ : Plane) : nAtiveTensorProbe χ (ξ 0) p.1 = 0 := by
      unfold nAtiveTensorProbe positiveProbe
      rw [ite_eq_right (by nlinarith [Real.pi_pos] : ¬0 < 2 * Real.pi * p.1)]
    simp only [doubleGeometricKernel, ite_eq_right hr, geometricProfileKernel, hz, zero_mul, smul_zero, mul_zero, integral_zero]

set_option maxHeartbeats 1600000 in
theorem doubleGeometricProfile_fourier (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ r, χ r ≠ 0 → A ≤ r ∧ r ≤ C) (hsψ : ∀ r, ψ r ≠ 0 → D ≤ r ∧ r ≤ E)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1)
    (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    doubleGeometricProfile B α β x = ∫ ξ : Plane, (𝓕 B) ξ *
      diGeometricProfile (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)) α β x := by
  have hi := integrable_geometricTensor B hχ hψ hsχ hsψ α β x
  calc
    _ = ∫ p : ℝ × ℝ, ∫ ξ : Plane, (𝓕 B) ξ *
        geometricProfileKernel (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)) α β (x / (4 * Real.pi)) p.1 p.2 := by
      apply integral_congr_ae
      exact Eventually.of_forall (doubleGeometricKernel_fourier B χ ψ hχone hψone α β hx)
    _ = ∫ ξ : Plane, ∫ p : ℝ × ℝ, (𝓕 B) ξ *
        geometricProfileKernel (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)) α β (x / (4 * Real.pi)) p.1 p.2 := by
      have hI : Integrable (Function.uncurry fun (ξ : Plane) (p : ℝ × ℝ) => (𝓕 B) ξ *
          geometricProfileKernel (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)) α β (x / (4 * Real.pi)) p.1 p.2)
          ((volume : Measure Plane).prod (volume : Measure (ℝ × ℝ))) := by
        simp only [Function.uncurry_def]
        exact hi
      exact (integral_integral_swap hI).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ξ
      dsimp only
      rw [integral_const_mul, diGeometricProfile_integral_pair
        (nAtiveTensorProbe_continuous hχ hsχ _) (nAtiveTensorProbe_continuous hψ hsψ _)
        (by positivity : 0 < Real.exp A / (2 * Real.pi)) (by positivity : 0 < Real.exp D / (2 * Real.pi))
        (fun s hs => nAtiveTensorProbe_support hsχ _ hs) (fun s hs => nAtiveTensorProbe_support hsψ _ hs) α β x]

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/GeometricAverages.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped FourierTransform


lemma integral_geometricTensor_slice (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ r, χ r ≠ 0 → A ≤ r ∧ r ≤ C) (hsψ : ∀ r, ψ r ≠ 0 → D ≤ r ∧ r ≤ E)
    (α β x : ℝ) (ξ : Plane) :
    (∫ p : ℝ × ℝ, (𝓕 B) ξ * geometricProfileKernel (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1))
      α β (x / (4 * Real.pi)) p.1 p.2) =
      (𝓕 B) ξ * diGeometricProfile (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)) α β x := by
  rw [integral_const_mul, diGeometricProfile_integral_pair
    (nAtiveTensorProbe_continuous hχ hsχ _) (nAtiveTensorProbe_continuous hψ hsψ _)
    (by positivity : 0 < Real.exp A / (2 * Real.pi)) (by positivity : 0 < Real.exp D / (2 * Real.pi))
    (fun s hs => nAtiveTensorProbe_support hsχ _ hs) (fun s hs => nAtiveTensorProbe_support hsψ _ hs) α β x]

lemma integrable_geometricProfile_fourier (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ r, χ r ≠ 0 → A ≤ r ∧ r ≤ C) (hsψ : ∀ r, ψ r ≠ 0 → D ≤ r ∧ r ≤ E)
    (α β x : ℝ) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ * diGeometricProfile (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)) α β x) := by
  have hi := (integrable_geometricTensor B hχ hψ hsχ hsψ α β x).integral_prod_left
  beta_reduce at hi
  simp_rw [integral_geometricTensor_slice B hχ hψ hsχ hsψ α β x] at hi
  exact hi

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/NativeCalculus.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial SpectralResolution
open scoped FourierTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma complexCFCRealMap_complex_smul (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (z : ℂ)
    (f : C(spectrum ℝ M, ℂ)) :
    complexCFCRealMap M hM (z • f) = z • complexCFCRealMap M hM f := complexContinuousCalculus_smul M hM z f

lemma integrable_doubleLogKProfile_operator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ C) (hsψ : ∀ v, ψ v ≠ 0 → D ≤ v ∧ v ≤ E) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ • complexContinuousCalculus M hM
      (diKTransformProfile (operatorCoordinate M) (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)))) := by
  have hi := (complexCFCRealMap M hM).integrable_comp
    (integrable_doubleLogKProfile_fourier (operatorCoordinate M) B hχ hψ hcχ hcψ hsχ hsψ)
  have he : (fun ξ : Plane => complexCFCRealMap M hM ((𝓕 B) ξ •
      diKTransformProfile (operatorCoordinate M) (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)))) =
      (fun ξ : Plane => (𝓕 B) ξ • complexContinuousCalculus M hM
        (diKTransformProfile (operatorCoordinate M) (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)))) := by
    funext ξ
    exact complexCFCRealMap_complex_smul M hM _ _
  rw [he] at hi
  exact hi

theorem doubleLogKProfile_operator_fourier (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ C) (hsψ : ∀ v, ψ v ≠ 0 → D ≤ v ∧ v ≤ E)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1) :
    complexContinuousCalculus M hM (doubleLogKProfile (operatorCoordinate M) B) =
      ∫ ξ : Plane, (𝓕 B) ξ • complexContinuousCalculus M hM
        (diKTransformProfile (operatorCoordinate M) (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1))) := by
  have hi := integrable_doubleLogKProfile_fourier (operatorCoordinate M) B hχ hψ hcχ hcψ hsχ hsψ
  have he := (complexCFCRealMap M hM).integral_comp_comm hi
  rw [doubleLogKProfile_fourier (operatorCoordinate M) B hχ hψ hcχ hcψ hsχ hsψ hχone hψone]
  rw [← complexCFCRealMap_apply, ← he]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ξ => by dsimp only; exact complexCFCRealMap_complex_smul M hM _ _)

def operatorPairing (u v : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)

lemma operatorPairing_apply (u v : H) (T : H →L[ℂ] H) : operatorPairing u v T = inner ℂ u (T v) := rfl

theorem doubleLogKProfile_pairing_fourier (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ C) (hsψ : ∀ v, ψ v ≠ 0 → D ≤ v ∧ v ≤ E)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1) (u v : H) :
    inner ℂ u (complexContinuousCalculus M hM (doubleLogKProfile (operatorCoordinate M) B) v) =
      ∫ ξ : Plane, (𝓕 B) ξ * inner ℂ u (complexContinuousCalculus M hM
        (diKTransformProfile (operatorCoordinate M) (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1))) v) := by
  have hi := integrable_doubleLogKProfile_operator M hM B hχ hψ hcχ hcψ hsχ hsψ
  have he := congrArg (operatorPairing u v)
    (doubleLogKProfile_operator_fourier M hM B hχ hψ hcχ hcψ hsχ hsψ hχone hψone)
  rw [← (operatorPairing u v).integral_comp_comm hi] at he
  simpa only [operatorPairing_apply, map_smul, smul_eq_mul] using he

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/PoincareUniform.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set MaassPoincare PoincareBound KuznetsovRadial SpectralProbe


set_option maxHeartbeats 1600000 in
lemma combinationL2_singleton {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    combinationL2 hN {n} (fun _ => 1) (fun _ => φ) (fun _ _ => hφ) hb (fun _ _ => hcut) =
      poincareL2 hN n hφ hb hcut := by
  apply Lp.ext
  have hc := (memLp_surfaceCombination hN {n} (fun _ => 1) (fun _ => φ) (fun _ _ => hφ) hb (fun _ _ => hcut)).coeFn_toLp
  have hp := (memLp_seriesOnSurface hN n hφ hb hcut).coeFn_toLp
  filter_upwards [hc, hp] with q hc hp
  change (combinationL2 hN {n} (fun _ => 1) (fun _ => φ) (fun _ _ => hφ) hb (fun _ _ => hcut)) q =
    surfaceCombination N {n} (fun _ => 1) (fun _ => φ) q at hc
  change (poincareL2 hN n hφ hb hcut) q = seriesOnSurface N n φ q at hp
  rw [hc, hp]
  simp only [surfaceCombination, Finset.sum_singleton, one_mul]

set_option maxHeartbeats 1600000 in
lemma poincareL2_norm_sq_bound {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ‖poincareL2 hN n hφ hb hcut‖ ^ 2 ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * ‖φ y‖ ^ 2 := by
  have hs := combinationL2_synthesis_bound hN {n} (fun _ => 1) (fun _ => φ) (fun _ _ => hφ) hb (fun _ _ => hcut)
  rw [combinationL2_singleton hN n hφ hb hcut] at hs
  simpa only [Finset.sum_singleton, norm_one, one_pow, one_mul] using hs

set_option maxHeartbeats 1600000 in
lemma nAtiveProbeSpectralVector_norm_sq_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0)
    {g : ℝ → ℂ} (hg : Continuous g) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) :
    ‖nAtiveProbeSpectralVector hN T n hn g‖ ^ 2 ≤
      (1 + Real.pi / ((N : ℝ) * (l / (n.natAbs : ℝ)))) * logMass g := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  let hφ := sqrtProfile_continuous hg (n.natAbs : ℝ)
  let hφcut : ∀ y : ℝ, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 → l / (n.natAbs : ℝ) ≤ y ∧ y ≤ U / (n.natAbs : ℝ) :=
    fun y hy => sqrtProfile_heightSupport hn0 hcut hy
  have he : nAtiveProbeSpectralVector hN T n hn g =
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
        (poincareL2 hN n hφ (div_pos hl hn0) hφcut) :=
    (band_project_scaledPoincare_eq_nAtive_calculus hN T n hn hg hl hcut (div_pos hl hn0) hφcut).symm
  rw [he]
  have hp := pow_le_pow_left₀ (norm_nonneg _) (surfaceSpectralProjection_norm_le hN (Icc 0 T) measurableSet_Icc
    (poincareL2 hN n hφ (div_pos hl hn0) hφcut)) 2
  apply hp.trans
  have hbound := poincareL2_norm_sq_bound hN n hφ (div_pos hl hn0) hφcut
  rw [sqrtProfile_mass g hn0] at hbound
  exact hbound

set_option maxHeartbeats 1600000 in
lemma nAtiveTensorProbe_logMass (χ : ℝ → ℝ) (t : ℝ) :
    logMass (nAtiveTensorProbe χ t) = logMass (nAtiveTensorProbe χ 0) := by
  unfold logMass nAtiveTensorProbe
  simp only [positiveProbe_norm]

set_option maxHeartbeats 1600000 in
theorem nAtiveTensorSpectralVector_uniform_bound {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n ≠ 0)
    {χ : ℝ → ℝ} (hc : Continuous χ) {A B : ℝ} (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (T t : ℝ) :
    ‖nAtiveProbeSpectralVector hN T n hn (nAtiveTensorProbe χ t)‖ ^ 2 ≤
      (1 + Real.pi / ((N : ℝ) * ((Real.exp A / (2 * Real.pi)) / (n.natAbs : ℝ)))) *
        logMass (nAtiveTensorProbe χ 0) := by
  have hh := nAtiveProbeSpectralVector_norm_sq_bound hN T n hn (nAtiveTensorProbe_continuous hc hχ t)
    (by positivity : 0 < Real.exp A / (2 * Real.pi)) (fun s hs => nAtiveTensorProbe_support hχ t hs)
  rwa [nAtiveTensorProbe_logMass] at hh

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/SpectralProbe/MixedGramIdentity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution PoincareBound
open scoped Topology ComplexConjugate


set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nAtiveK_mixed_scaled_gram {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, sqrtProfile h (m.natAbs : ℝ) y ≠ 0 → c ≤ y ∧ y ≤ C) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u) (nAtiveProbeSpectralVector (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m hm h))
      (nAtiveProbeSpectralVector (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n hn g)) atTop
      (𝓝 (∑ q ∈ mixedActiveModuliFinset (by omega : 0 < u) hv hb hc,
        conj (mixedKloostermanSum q m n) *
          ((1 / mixedRealModulus q : ℝ) • diGeometricProfile g h (n.sign : ℝ) (m.sign : ℝ)
            (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / mixedRealModulus q)))) := by
  have hnlim := nAtiveProbeSpectralVector_tendsto (Nat.mul_pos (by omega : 0 < u) hv) n hn hg hl hgcut hb hφcut
  have hmlim := nAtiveProbeSpectralVector_tendsto (Nat.mul_pos (by omega : 0 < u) hv) m hm hh hk hhcut hc hψcut
  have hU : Tendsto (fun j : ℕ => CuspTransport.unitary w (by omega : 0 < u)
      (nAtiveProbeSpectralVector (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m hm h)) atTop
      (𝓝 (CuspTransport.unitary w (by omega : 0 < u)
        (poincareL2 (Nat.mul_pos (by omega : 0 < u) hv) m (sqrtProfile_continuous hh _) hc hψcut))) := by
    exact ((CuspTransport.unitary w (by omega : 0 < u)).continuous.tendsto
      (poincareL2 (Nat.mul_pos (by omega : 0 < u) hv) m (sqrtProfile_continuous hh _) hc hψcut)).comp hmlim
  have hs := hU.inner (𝕜 := ℂ) hnlim
  rw [poincareL2_inner_mixed_geometric w hu hv n m (sqrtProfile_continuous hg _)
    (sqrtProfile_continuous hh _) hb hc hφcut hψcut] at hs
  have hmod (q : MixedModulus u v) := realModulusGram_scaled_eq_diGeometricProfile n m hn hm g h
    (mixedRealModulus q) (lt_of_lt_of_le zero_lt_one (mixedRealModulus_one_le (by omega : 0 < u) q))
  simpa only [hmod] using hs

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma mixed_nAtiveProbe_gram_pairing {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (T : ℝ) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (g h : ℝ → ℂ) :
    inner ℂ (CuspTransport.unitary w hu (nAtiveProbeSpectralVector (Nat.mul_pos hu hv) T m hm h))
      (nAtiveProbeSpectralVector (Nat.mul_pos hu hv) T n hn g) =
    inner ℂ (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) T m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (diKTransformProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) T)) g h)
        (bandRadialCoefficient (Nat.mul_pos hu hv) T n hn)) := by
  have hmove : complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
      (nAtiveProbeProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) T)) h)
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) T m hm)) =
    CuspTransport.unitary w hu (nAtiveProbeSpectralVector (Nat.mul_pos hu hv) T m hm h) :=
    band_complexContinuousCalculus_unitary w hu hv T (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T) _ _
  rw [← hmove]
  exact complexContinuousCalculus_gram _ _ _ _ _ _

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nAtiveDI_mixed_product_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, sqrtProfile h (m.natAbs : ℝ) y ≠ 0 → c ≤ y ∧ y ≤ C) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u) (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (diKTransformProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))) g h)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n hn))) atTop
      (𝓝 (∑ q ∈ mixedActiveModuliFinset (by omega : 0 < u) hv hb hc,
        conj (mixedKloostermanSum q m n) *
          ((1 / mixedRealModulus q : ℝ) • diGeometricProfile g h (n.sign : ℝ) (m.sign : ℝ)
            (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / mixedRealModulus q)))) := by
  have hs := nAtiveK_mixed_scaled_gram w hu hv n m hn hm hg hh hl hk hgcut hhcut hb hc hφcut hψcut
  simpa only [mixed_nAtiveProbe_gram_pairing w (by omega : 0 < u) hv] using hs

end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/DoubleHeight/TensorProductBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set MaassPoincare PoincareBound KuznetsovRadial SpectralResolution SpectralProbe


set_option maxHeartbeats 1600000 in
def tensorProbeSquareBudget (N : ℕ) (n : ℤ) (χ : ℝ → ℝ) (A : ℝ) : ℝ :=
  (1 + Real.pi / ((N : ℝ) * ((Real.exp A / (2 * Real.pi)) / (n.natAbs : ℝ)))) * logMass (nAtiveTensorProbe χ 0)

set_option maxHeartbeats 1600000 in
lemma tensorProbeSquareBudget_nonneg {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n ≠ 0)
    {χ : ℝ → ℝ} (hc : Continuous χ) {A B : ℝ} (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) :
    0 ≤ tensorProbeSquareBudget N n χ A :=
  (sq_nonneg ‖nAtiveProbeSpectralVector hN 0 n hn (nAtiveTensorProbe χ 0)‖).trans
    (nAtiveTensorSpectralVector_uniform_bound hN n hn hc hχ 0 0)

set_option maxHeartbeats 1600000 in
theorem mixed_tensor_product_pairing_bound {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (T : ℝ) (ξ : Plane) :
    ‖inner ℂ (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) T m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (diKTransformProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) T))
          (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)))
        (bandRadialCoefficient (Nat.mul_pos hu hv) T n hn))‖ ≤
      (tensorProbeSquareBudget (u * v) n χ A + tensorProbeSquareBudget (u * v) m ψ D) / 2 := by
  rw [← mixed_nAtiveProbe_gram_pairing w hu hv]
  have hnB := nAtiveTensorSpectralVector_uniform_bound (Nat.mul_pos hu hv) n hn hχ hsχ T (ξ 0)
  have hmB := nAtiveTensorSpectralVector_uniform_bound (Nat.mul_pos hu hv) m hm hψ hsψ T (-ξ 1)
  have hinner := norm_inner_le_norm (𝕜 := ℂ)
    (CuspTransport.unitary w hu (nAtiveProbeSpectralVector (Nat.mul_pos hu hv) T m hm (nAtiveTensorProbe ψ (-ξ 1))))
    (nAtiveProbeSpectralVector (Nat.mul_pos hu hv) T n hn (nAtiveTensorProbe χ (ξ 0)))
  rw [(CuspTransport.unitary w hu).norm_map] at hinner
  change ‖nAtiveProbeSpectralVector (Nat.mul_pos hu hv) T n hn (nAtiveTensorProbe χ (ξ 0))‖ ^ 2 ≤
    tensorProbeSquareBudget (u * v) n χ A at hnB
  change ‖nAtiveProbeSpectralVector (Nat.mul_pos hu hv) T m hm (nAtiveTensorProbe ψ (-ξ 1))‖ ^ 2 ≤
    tensorProbeSquareBudget (u * v) m ψ D at hmB
  apply hinner.trans
  nlinarith [sq_nonneg (‖nAtiveProbeSpectralVector (Nat.mul_pos hu hv) T n hn (nAtiveTensorProbe χ (ξ 0))‖ -
    ‖nAtiveProbeSpectralVector (Nat.mul_pos hu hv) T m hm (nAtiveTensorProbe ψ (-ξ 1))‖)]

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/MixedTensorLimit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe PoincareBound
open scoped Topology FourierTransform


set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
def tensorHeight (n : ℤ) (A : ℝ) : ℝ := (Real.exp A / (2 * Real.pi)) / (n.natAbs : ℝ)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma tensorHeight_pos (n : ℤ) (hn : n ≠ 0) (A : ℝ) : 0 < tensorHeight n A :=
  div_pos (by positivity) (by exact_mod_cast Int.natAbs_pos.mpr hn)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma tensorProfile_heightSupport (n : ℤ) (hn : n ≠ 0) {χ : ℝ → ℝ} {A C : ℝ}
    (hsχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ C) (t : ℝ) :
    ∀ y, sqrtProfile (nAtiveTensorProbe χ t) (n.natAbs : ℝ) y ≠ 0 → tensorHeight n A ≤ y ∧ y ≤ tensorHeight n C :=
  fun y hy => sqrtProfile_heightSupport (by exact_mod_cast Int.natAbs_pos.mpr hn)
    (fun s hs => nAtiveTensorProbe_support hsχ t hs) hy

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
def mixedTensorSpectralPair {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (χ ψ : ℝ → ℝ) (T : ℝ) (ξ : Plane) : ℂ :=
  inner ℂ (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) T m hm))
    (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
      (diKTransformProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) T))
        (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)))
      (bandRadialCoefficient (Nat.mul_pos hu hv) T n hn))

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
def mixedTensorGeometricSum {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (χ ψ : ℝ → ℝ) (A D : ℝ) (ξ : Plane) : ℂ :=
  ∑ q ∈ mixedActiveModuliFinset hu hv (tensorHeight_pos n hn A) (tensorHeight_pos m hm D),
    star (mixedKloostermanSum q m n) *
      ((1 / mixedRealModulus q : ℝ) • diGeometricProfile (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1))
        (n.sign : ℝ) (m.sign : ℝ) (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / mixedRealModulus q))

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma mixedTensorSpectralPair_tendsto {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (ξ : Plane) :
    Tendsto (fun j : ℕ => mixedTensorSpectralPair w (by omega) hv n m hn hm χ ψ (j : ℝ) ξ) atTop
      (𝓝 (mixedTensorGeometricSum (by omega : 0 < u) hv n m hn hm χ ψ A D ξ)) := by
  exact nAtiveDI_mixed_product_trace w hu hv n m hn hm
    (nAtiveTensorProbe_continuous hχ hsχ _) (nAtiveTensorProbe_continuous hψ hsψ _)
    (by positivity : 0 < Real.exp A / (2 * Real.pi)) (by positivity : 0 < Real.exp D / (2 * Real.pi))
    (fun s hs => nAtiveTensorProbe_support hsχ _ hs) (fun s hs => nAtiveTensorProbe_support hsψ _ hs)
    (tensorHeight_pos n hn A) (tensorHeight_pos m hm D)
    (tensorProfile_heightSupport n hn hsχ _) (tensorProfile_heightSupport m hm hsψ _)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma integrable_mixedTensorSpectralPair {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E) (T : ℝ) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ * mixedTensorSpectralPair w hu hv n m hn hm χ ψ T ξ) := by
  have hi := (operatorPairing (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) T m hm))
      (bandRadialCoefficient (Nat.mul_pos hu hv) T n hn)).integrable_comp
    (integrable_doubleLogKProfile_operator (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T) B hχ hψ hcχ hcψ hsχ hsψ)
  convert hi using 1
  funext ξ
  simp only [operatorPairing_apply, map_smul, smul_eq_mul, mixedTensorSpectralPair]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nAtiveDI_mixed_tensor_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1) (hψone : ∀ x y, B !₂[x, y] ≠ 0 → ψ y = 1) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega) (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))) B)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n hn))) atTop
      (𝓝 (∫ ξ : Plane, (𝓕 B) ξ * mixedTensorGeometricSum (by omega : 0 < u) hv n m hn hm χ ψ A D ξ)) := by
  let hu0 : 0 < u := by omega
  let R := (tensorProbeSquareBudget (u * v) n χ A + tensorProbeSquareBudget (u * v) m ψ D) / 2
  have hR : 0 ≤ R := div_nonneg
    (add_nonneg (tensorProbeSquareBudget_nonneg (Nat.mul_pos hu0 hv) n hn hχ hsχ)
      (tensorProbeSquareBudget_nonneg (Nat.mul_pos hu0 hv) m hm hψ hsψ)) (by norm_num)
  have hFi : Integrable (fun ξ : Plane => ‖(𝓕 B) ξ‖ * R) (volume : Measure Plane) := (𝓕 B).integrable.norm.mul_const R
  have hmeas (j : ℕ) := (integrable_mixedTensorSpectralPair w hu0 hv n m hn hm B hχ hψ hcχ hcψ hsχ hsψ (j : ℝ)).aestronglyMeasurable
  have hbound (j : ℕ) : ∀ᵐ ξ : Plane, ‖(𝓕 B) ξ * mixedTensorSpectralPair w hu0 hv n m hn hm χ ψ (j : ℝ) ξ‖ ≤ ‖(𝓕 B) ξ‖ * R := by
    apply Filter.Eventually.of_forall
    intro ξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (mixed_tensor_product_pairing_bound w hu0 hv n m hn hm hχ hψ hsχ hsψ _ ξ) (norm_nonneg _)
  have hlim : ∀ᵐ ξ : Plane, Tendsto (fun j : ℕ => (𝓕 B) ξ * mixedTensorSpectralPair w hu0 hv n m hn hm χ ψ (j : ℝ) ξ) atTop
      (𝓝 ((𝓕 B) ξ * mixedTensorGeometricSum hu0 hv n m hn hm χ ψ A D ξ)) := by
    exact Filter.Eventually.of_forall (fun ξ => tendsto_const_nhds.mul (mixedTensorSpectralPair_tendsto w hu hv n m hn hm hχ hψ hsχ hsψ ξ))
  have hdc : Tendsto (fun j : ℕ => ∫ ξ : Plane, (𝓕 B) ξ * mixedTensorSpectralPair w hu0 hv n m hn hm χ ψ (j : ℝ) ξ)
      atTop (𝓝 (∫ ξ : Plane, (𝓕 B) ξ * mixedTensorGeometricSum hu0 hv n m hn hm χ ψ A D ξ)) :=
    tendsto_integral_of_dominated_convergence _ hmeas hFi hbound hlim
  have he (j : ℕ) : inner ℂ
      (CuspTransport.unitary w hu0 (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ)) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) B)
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) n hn)) =
      ∫ ξ : Plane, (𝓕 B) ξ * mixedTensorSpectralPair w hu0 hv n m hn hm χ ψ (j : ℝ) ξ :=
    doubleLogKProfile_pairing_fourier _ _ B hχ hψ hcχ hcψ hsχ hsψ hχone hψone _ _
  simp_rw [← he] at hdc
  exact hdc

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/MixedTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
open scoped Topology FourierTransform


set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nAtiveDI_mixed_double_height_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1) (hψone : ∀ x y, B !₂[x, y] ≠ 0 → ψ y = 1) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega) (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))) B)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n hn))) atTop
      (𝓝 (∑ q ∈ mixedActiveModuliFinset (by omega : 0 < u) hv (tensorHeight_pos n hn A) (tensorHeight_pos m hm D),
        star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) • doubleGeometricProfile B
          (n.sign : ℝ) (m.sign : ℝ) (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / mixedRealModulus q)))) := by
  let hu0 : 0 < u := by omega
  let s := mixedActiveModuliFinset hu0 hv (tensorHeight_pos n hn A) (tensorHeight_pos m hm D)
  let X : MixedModulus u v → ℝ := fun q => 4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / mixedRealModulus q
  have hX (q : MixedModulus u v) : 0 < X q := by
    have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
    have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
    exact div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hn0 hm0)))
      (lt_of_lt_of_le zero_lt_one (mixedRealModulus_one_le hu0 q))
  let F : MixedModulus u v → Plane → ℂ := fun q ξ => (𝓕 B) ξ *
    diGeometricProfile (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)) (n.sign : ℝ) (m.sign : ℝ) (X q)
  have hF (q : MixedModulus u v) : Integrable (F q) :=
    integrable_geometricProfile_fourier B hχ hψ hsχ hsψ _ _ _
  have hterms (q : MixedModulus u v) : Integrable (fun ξ : Plane =>
      star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) • F q ξ)) :=
    ((hF q).smul (1 / mixedRealModulus q : ℝ)).const_mul _
  have hpoint (ξ : Plane) : (𝓕 B) ξ * mixedTensorGeometricSum hu0 hv n m hn hm χ ψ A D ξ =
      ∑ q ∈ s, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) • F q ξ) := by
    unfold mixedTensorGeometricSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [F, X, Complex.real_smul]
    ring
  have he : (∫ ξ : Plane, (𝓕 B) ξ * mixedTensorGeometricSum hu0 hv n m hn hm χ ψ A D ξ) =
      ∑ q ∈ s, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
        doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ) (X q)) := by
    calc
      _ = ∫ ξ : Plane, ∑ q ∈ s, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) • F q ξ) :=
        integral_congr_ae (Eventually.of_forall hpoint)
      _ = ∑ q ∈ s, ∫ ξ : Plane, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) • F q ξ) :=
        integral_finsetSum s (fun q _ => hterms q)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [integral_const_mul, integral_smul]
        congr 2
        exact (doubleGeometricProfile_fourier B hχ hψ hsχ hsψ hχone hψone _ _ (hX q)).symm
  have hs := nAtiveDI_mixed_tensor_trace w hu hv n m hn hm B hχ hψ hcχ hcψ hsχ hsψ hχone hψone
  rw [he] at hs
  exact hs

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/GeometricFubini.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial
open scoped FourierTransform


theorem integrable_doubleGeometricKernel (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ r, χ r ≠ 0 → A ≤ r ∧ r ≤ C) (hsψ : ∀ r, ψ r ≠ 0 → D ≤ r ∧ r ≤ E)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1)
    (α β : ℝ) {x : ℝ} (hx : 0 < x) : Integrable (doubleGeometricKernel B α β x) := by
  have hi := (integrable_geometricTensor B hχ hψ hsχ hsψ α β x).integral_prod_right
  apply hi.congr
  exact Eventually.of_forall (fun p => (doubleGeometricKernel_fourier B χ ψ hχone hψone α β hx p).symm)

theorem doubleGeometricProfile_eq_swapped_positive (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ r, χ r ≠ 0 → A ≤ r ∧ r ≤ C) (hsψ : ∀ r, ψ r ≠ 0 → D ≤ r ∧ r ≤ E)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1)
    (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    doubleGeometricProfile B α β x =
      ∫ s : ℝ, ∫ r in Ioi (0 : ℝ), doubleGeometricKernel B α β x (r, s) := by
  have hi := integrable_doubleGeometricKernel B hχ hψ hsχ hsψ hχone hψone α β hx
  unfold doubleGeometricProfile
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  dsimp only
  by_cases hr : 0 < r
  · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
  · simp only [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr), doubleGeometricKernel, ite_eq_right hr]

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/OrdinaryDiagonal.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial SpectralProbe
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 1600000 in
def tensorDiagonal (χ ψ : ℝ → ℝ) (ξ : Plane) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (1 / r : ℝ) •
    (nAtiveTensorProbe χ (ξ 0) r * star (nAtiveTensorProbe ψ (-ξ 1) r))

set_option maxHeartbeats 1600000 in
def doubleDiagonal (B : SchwartzMap Plane ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (1 / r : ℝ) •
    B !₂[Real.log (2 * Real.pi * r), Real.log (2 * Real.pi * r)]

set_option maxHeartbeats 1600000 in
lemma tensorDiagonal_eq_log (χ ψ : ℝ → ℝ) (ξ : Plane) :
    tensorDiagonal χ ψ ξ = ∫ t : ℝ, logProbe χ (ξ 0) t * star (logProbe ψ (-ξ 1) t) := by
  unfold tensorDiagonal nAtiveTensorProbe
  rw [complex_logIntegral_dilate (fun a => positiveProbe χ (ξ 0) a * star (positiveProbe ψ (-ξ 1) a))
    (by positivity : 0 < 2 * Real.pi)]
  calc
    _ = ∫ r in Ioi (0 : ℝ), r⁻¹ •
        (logProbe χ (ξ 0) (Real.log r) * star (logProbe ψ (-ξ 1) (Real.log r))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      simp only [positiveProbe, ite_eq_left (show 0 < r from hr), one_div]
    _ = _ := integral_comp_log_Ioi_zero (fun t : ℝ => logProbe χ (ξ 0) t * star (logProbe ψ (-ξ 1) t))

set_option maxHeartbeats 1600000 in
lemma doubleDiagonal_eq_log (B : SchwartzMap Plane ℂ) :
    doubleDiagonal B = ∫ t : ℝ, B !₂[t, t] := by
  unfold doubleDiagonal
  rw [complex_logIntegral_dilate (fun a => B !₂[Real.log a, Real.log a]) (by positivity : 0 < 2 * Real.pi)]
  simpa only [one_div] using integral_comp_log_Ioi_zero (fun t : ℝ => B !₂[t, t])

set_option maxHeartbeats 1600000 in
lemma integrable_diagonalTensor (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ}
    (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) :
    Integrable (fun p : Plane × ℝ => (𝓕 B) p.1 *
      (logProbe χ (p.1 0) p.2 * star (logProbe ψ (-p.1 1) p.2))) := by
  have hbase : Integrable (fun t : ℝ => |χ t| * |ψ t|) :=
    (hχ.abs.mul hψ.abs).integrable_of_hasCompactSupport hcχ.abs.mul_right
  have hF : Integrable (fun ξ : Plane => (𝓕 B) ξ) (volume : Measure Plane) := (𝓕 B).integrable
  have hmajor := hF.norm.mul_prod hbase
  have hm : Continuous (fun p : Plane × ℝ => (𝓕 B) p.1 *
      (logProbe χ (p.1 0) p.2 * star (logProbe ψ (-p.1 1) p.2))) := by
    unfold logProbe
    fun_prop
  apply hmajor.mono' hm.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by rw [norm_mul, norm_mul, norm_star, logProbe_norm, logProbe_norm])

set_option maxHeartbeats 1600000 in
lemma integrable_tensorDiagonal_fourier (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ}
    (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ * tensorDiagonal χ ψ ξ) := by
  have hh := (integrable_diagonalTensor B hχ hψ hcχ).integral_prod_left
  simpa only [integral_const_mul, tensorDiagonal_eq_log] using hh

set_option maxHeartbeats 1600000 in
theorem doubleDiagonal_fourier (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ}
    (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ)
    (hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1) (hψone : ∀ x y, B !₂[x, y] ≠ 0 → ψ y = 1) :
    doubleDiagonal B = ∫ ξ : Plane, (𝓕 B) ξ * tensorDiagonal χ ψ ξ := by
  rw [doubleDiagonal_eq_log]
  calc
    _ = ∫ t : ℝ, ∫ ξ : Plane, (𝓕 B) ξ *
        (logProbe χ (ξ 0) t * star (logProbe ψ (-ξ 1) t)) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => fourier_tensor_decomposition B χ ψ hχone hψone t t)
    _ = ∫ ξ : Plane, ∫ t : ℝ, (𝓕 B) ξ *
        (logProbe χ (ξ 0) t * star (logProbe ψ (-ξ 1) t)) := by
      have hI : Integrable (Function.uncurry fun (ξ : Plane) (t : ℝ) => (𝓕 B) ξ *
          (logProbe χ (ξ 0) t * star (logProbe ψ (-ξ 1) t)))
          ((volume : Measure Plane).prod (volume : Measure ℝ)) := by
        simp only [Function.uncurry_def]
        exact integrable_diagonalTensor B hχ hψ hcχ
      exact (integral_integral_swap hI).symm
    _ = _ := by simp only [integral_const_mul, tensorDiagonal_eq_log]

end

end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/OrdinaryTensorLimit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe PoincareBound
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
def ordinaryTensorSpectralPair {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (χ ψ : ℝ → ℝ) (T : ℝ) (ξ : Plane) : ℂ :=
  inner ℂ (bandRadialCoefficient hN T m hm)
    (complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (diKTransformProfile (operatorCoordinate (bandLaplacian hN T))
        (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1))) (bandRadialCoefficient hN T n hn))

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
def ordinaryTensorGeometricSum {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (χ ψ : ℝ → ℝ) (A D : ℝ) (ξ : Plane) : ℂ :=
  (if n = m then tensorDiagonal χ ψ ξ else 0) +
    ∑ q ∈ activeModuliFinset N (tensorHeight_pos n hn A) (tensorHeight_pos m hm D),
      conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
        ((1 / (q.val : ℝ) : ℝ) • diGeometricProfile (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1))
          (n.sign : ℝ) (m.sign : ℝ) (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q.val))

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma ordinaryTensorSpectralPair_eq_gram {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (χ ψ : ℝ → ℝ) (T : ℝ) (ξ : Plane) :
    ordinaryTensorSpectralPair hN n m hn hm χ ψ T ξ =
      inner ℂ (nAtiveProbeSpectralVector hN T m hm (nAtiveTensorProbe ψ (-ξ 1)))
        (nAtiveProbeSpectralVector hN T n hn (nAtiveTensorProbe χ (ξ 0))) := by
  exact (complexContinuousCalculus_gram (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (nAtiveProbeProfile (operatorCoordinate (bandLaplacian hN T)) (nAtiveTensorProbe χ (ξ 0)))
    (nAtiveProbeProfile (operatorCoordinate (bandLaplacian hN T)) (nAtiveTensorProbe ψ (-ξ 1))) _ _).symm

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma ordinaryTensorSpectralPair_tendsto {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (ξ : Plane) :
    Tendsto (fun j : ℕ => ordinaryTensorSpectralPair hN n m hn hm χ ψ (j : ℝ) ξ) atTop
      (𝓝 (ordinaryTensorGeometricSum hN n m hn hm χ ψ A D ξ)) := by
  have hh := nAtiveK_scaled_gram_diGeometric hN n m hn hm
    (nAtiveTensorProbe_continuous hχ hsχ (ξ 0)) (nAtiveTensorProbe_continuous hψ hsψ (-ξ 1))
    (by positivity : 0 < Real.exp A / (2 * Real.pi)) (by positivity : 0 < Real.exp D / (2 * Real.pi))
    (fun s hs => nAtiveTensorProbe_support hsχ (ξ 0) hs) (fun s hs => nAtiveTensorProbe_support hsψ (-ξ 1) hs)
    (tensorHeight_pos n hn A) (tensorHeight_pos m hm D)
    (tensorProfile_heightSupport n hn hsχ (ξ 0)) (tensorProfile_heightSupport m hm hsψ (-ξ 1))
  simpa only [ordinaryTensorSpectralPair_eq_gram, ordinaryTensorGeometricSum, tensorDiagonal, Complex.star_def] using hh

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma ordinary_tensor_product_pairing_bound {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (T : ℝ) (ξ : Plane) :
    ‖ordinaryTensorSpectralPair hN n m hn hm χ ψ T ξ‖ ≤
      (tensorProbeSquareBudget N n χ A + tensorProbeSquareBudget N m ψ D) / 2 := by
  rw [ordinaryTensorSpectralPair_eq_gram]
  have hnB := nAtiveTensorSpectralVector_uniform_bound hN n hn hχ hsχ T (ξ 0)
  have hmB := nAtiveTensorSpectralVector_uniform_bound hN m hm hψ hsψ T (-ξ 1)
  have hinner := norm_inner_le_norm (𝕜 := ℂ)
    (nAtiveProbeSpectralVector hN T m hm (nAtiveTensorProbe ψ (-ξ 1)))
    (nAtiveProbeSpectralVector hN T n hn (nAtiveTensorProbe χ (ξ 0)))
  change ‖nAtiveProbeSpectralVector hN T n hn (nAtiveTensorProbe χ (ξ 0))‖ ^ 2 ≤ tensorProbeSquareBudget N n χ A at hnB
  change ‖nAtiveProbeSpectralVector hN T m hm (nAtiveTensorProbe ψ (-ξ 1))‖ ^ 2 ≤ tensorProbeSquareBudget N m ψ D at hmB
  apply hinner.trans
  nlinarith [sq_nonneg (‖nAtiveProbeSpectralVector hN T n hn (nAtiveTensorProbe χ (ξ 0))‖ -
    ‖nAtiveProbeSpectralVector hN T m hm (nAtiveTensorProbe ψ (-ξ 1))‖)]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma integrable_ordinaryTensorSpectralPair {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E) (T : ℝ) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ * ordinaryTensorSpectralPair hN n m hn hm χ ψ T ξ) := by
  have hi := (operatorPairing (bandRadialCoefficient hN T m hm) (bandRadialCoefficient hN T n hn)).integrable_comp
    (integrable_doubleLogKProfile_operator (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      B hχ hψ hcχ hcψ hsχ hsψ)
  convert hi using 1
  funext ξ
  simp only [operatorPairing_apply, map_smul, smul_eq_mul, ordinaryTensorSpectralPair]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nAtiveDI_ordinary_tensor_trace {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1) (hψone : ∀ x y, B !₂[x, y] ≠ 0 → ψ y = 1) :
    Tendsto (fun j : ℕ => inner ℂ (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) B)
          (bandRadialCoefficient hN (j : ℝ) n hn))) atTop
      (𝓝 (∫ ξ : Plane, (𝓕 B) ξ * ordinaryTensorGeometricSum hN n m hn hm χ ψ A D ξ)) := by
  let R := (tensorProbeSquareBudget N n χ A + tensorProbeSquareBudget N m ψ D) / 2
  have hR : 0 ≤ R := div_nonneg
    (add_nonneg (tensorProbeSquareBudget_nonneg hN n hn hχ hsχ)
      (tensorProbeSquareBudget_nonneg hN m hm hψ hsψ)) (by norm_num)
  have hFi : Integrable (fun ξ : Plane => ‖(𝓕 B) ξ‖ * R) := (𝓕 B).integrable.norm.mul_const R
  have hmeas (j : ℕ) := (integrable_ordinaryTensorSpectralPair hN n m hn hm B hχ hψ hcχ hcψ hsχ hsψ (j : ℝ)).aestronglyMeasurable
  have hbound (j : ℕ) : ∀ᵐ ξ : Plane, ‖(𝓕 B) ξ * ordinaryTensorSpectralPair hN n m hn hm χ ψ (j : ℝ) ξ‖ ≤ ‖(𝓕 B) ξ‖ * R := by
    apply Eventually.of_forall
    intro ξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ordinary_tensor_product_pairing_bound hN n m hn hm hχ hψ hsχ hsψ _ ξ) (norm_nonneg _)
  have hlim : ∀ᵐ ξ : Plane, Tendsto (fun j : ℕ => (𝓕 B) ξ * ordinaryTensorSpectralPair hN n m hn hm χ ψ (j : ℝ) ξ) atTop
      (𝓝 ((𝓕 B) ξ * ordinaryTensorGeometricSum hN n m hn hm χ ψ A D ξ)) :=
    Eventually.of_forall (fun ξ => tendsto_const_nhds.mul (ordinaryTensorSpectralPair_tendsto hN n m hn hm hχ hψ hsχ hsψ ξ))
  have hdc : Tendsto (fun j : ℕ => ∫ ξ : Plane, (𝓕 B) ξ * ordinaryTensorSpectralPair hN n m hn hm χ ψ (j : ℝ) ξ)
      atTop (𝓝 (∫ ξ : Plane, (𝓕 B) ξ * ordinaryTensorGeometricSum hN n m hn hm χ ψ A D ξ)) :=
    tendsto_integral_of_dominated_convergence _ hmeas hFi hbound hlim
  have he (j : ℕ) : inner ℂ (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) B) (bandRadialCoefficient hN (j : ℝ) n hn)) =
      ∫ ξ : Plane, (𝓕 B) ξ * ordinaryTensorSpectralPair hN n m hn hm χ ψ (j : ℝ) ξ :=
    doubleLogKProfile_pairing_fourier _ _ B hχ hψ hcχ hcψ hsχ hsψ hχone hψone _ _
  simp_rw [← he] at hdc
  exact hdc

end

end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/OrdinaryTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nAtiveDI_ordinary_double_height_trace {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1) (hψone : ∀ x y, B !₂[x, y] ≠ 0 → ψ y = 1) :
    Tendsto (fun j : ℕ => inner ℂ (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) B)
          (bandRadialCoefficient hN (j : ℝ) n hn))) atTop
      (𝓝 ((if n = m then doubleDiagonal B else 0) +
        ∑ q ∈ activeModuliFinset N (tensorHeight_pos n hn A) (tensorHeight_pos m hm D),
          conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
            ((1 / (q.val : ℝ) : ℝ) • doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ)
              (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q.val)))) := by
  let s := activeModuliFinset N (tensorHeight_pos n hn A) (tensorHeight_pos m hm D)
  let X : Modulus N → ℝ := fun q => 4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q.val
  have hX (q : Modulus N) : 0 < X q := by
    have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
    have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
    exact div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hn0 hm0)))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q.val))
  let F : Modulus N → Plane → ℂ := fun q ξ => (𝓕 B) ξ *
    diGeometricProfile (nAtiveTensorProbe χ (ξ 0)) (nAtiveTensorProbe ψ (-ξ 1)) (n.sign : ℝ) (m.sign : ℝ) (X q)
  have hF (q : Modulus N) : Integrable (F q) :=
    integrable_geometricProfile_fourier B hχ hψ hsχ hsψ _ _ _
  have hterms (q : Modulus N) : Integrable (fun ξ : Plane =>
      conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) • F q ξ)) :=
    ((hF q).smul (1 / (q.val : ℝ) : ℝ)).const_mul _
  have hdiag : Integrable (fun ξ : Plane => (𝓕 B) ξ * (if n = m then tensorDiagonal χ ψ ξ else 0)) := by
    by_cases hnm : n = m
    · simpa only [hnm, ↓reduceIte] using integrable_tensorDiagonal_fourier B hχ hψ hcχ
    · simp only [hnm, ↓reduceIte, mul_zero]
      exact integrable_zero _ _ _
  have hsum := integrable_finsetSum s (fun q _ => hterms q)
  have hpoint (ξ : Plane) : (𝓕 B) ξ * ordinaryTensorGeometricSum hN n m hn hm χ ψ A D ξ =
      (𝓕 B) ξ * (if n = m then tensorDiagonal χ ψ ξ else 0) +
        ∑ q ∈ s, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) • F q ξ) := by
    unfold ordinaryTensorGeometricSum
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    simp only [F, X, Complex.real_smul]
    ring
  have hdiagEq : (∫ ξ : Plane, (𝓕 B) ξ * (if n = m then tensorDiagonal χ ψ ξ else 0)) =
      if n = m then doubleDiagonal B else 0 := by
    by_cases hnm : n = m
    · simpa only [hnm, ↓reduceIte] using (doubleDiagonal_fourier B hχ hψ hcχ hχone hψone).symm
    · simp only [hnm, ↓reduceIte, mul_zero, integral_zero]
  have he : (∫ ξ : Plane, (𝓕 B) ξ * ordinaryTensorGeometricSum hN n m hn hm χ ψ A D ξ) =
      (if n = m then doubleDiagonal B else 0) +
        ∑ q ∈ s, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
          ((1 / (q.val : ℝ) : ℝ) • doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ) (X q)) := by
    calc
      _ = ∫ ξ : Plane, (𝓕 B) ξ * (if n = m then tensorDiagonal χ ψ ξ else 0) +
          ∑ q ∈ s, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) • F q ξ) :=
        integral_congr_ae (Eventually.of_forall hpoint)
      _ = _ := by
        rw [integral_add hdiag hsum, hdiagEq, integral_finsetSum s (fun q _ => hterms q)]
        congr 1
        apply Finset.sum_congr rfl
        intro q hq
        rw [integral_const_mul, integral_smul]
        congr 2
        exact (doubleGeometricProfile_fourier B hχ hψ hsχ hsψ hχone hψone _ _ (hX q)).symm
  have hs := nAtiveDI_ordinary_tensor_trace hN n m hn hm B hχ hψ hcχ hcψ hsχ hsψ hχone hψone
  rw [he] at hs
  exact hs

end

end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/SameSignWatsonDiagonal.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped ContDiff

lemma cutoffWatsonSchwartz_diagonal {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (t : ℝ) :
    cutoffWatsonSchwartz hφ hl hD hcut !₂[t, t] =
      (1 / Real.pi ^ 2 : ℝ) • (Real.exp t • ((2 : ℝ) • φ (2 * Real.exp t))) := by
  rw [cutoffWatsonSchwartz_apply]
  simp only [cutoffWatsonLogKernel,
    Matrix.cons_val_zero, Matrix.cons_val_one, watsonLogP, watsonLogD,
    sub_self, zero_div, watsonCutoff_zero, mul_one]
  have he : (t + t) / 2 = t := by ring
  rw [he]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_ofNat]
  ring

theorem doubleDiagonal_cutoffWatson {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    doubleDiagonal (cutoffWatsonSchwartz hφ hl hD hcut) =
      (1 / Real.pi ^ 2 : ℝ) • ∫ P in Ioi (0 : ℝ), φ P := by
  rw [doubleDiagonal_eq_log]
  simp_rw [cutoffWatsonSchwartz_diagonal hφ hl hD hcut]
  rw [integral_smul, integral_comp_exp (fun a : ℝ => (2 : ℝ) • φ (2 * a)), integral_smul]
  congr 1
  simpa only [mul_zero] using integral_comp_mul_left_Ioi' φ 0 (by norm_num : (0 : ℝ) < 2)

end

end Erdos287.DoubleHeight
end

