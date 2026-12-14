import Mathlib
import Conjectures.Tfc.Tf000.KernelIntegrability
import Conjectures.Tfc.Tf001.PotentialRegularity
import Conjectures.Tfc.Tf004.SolutionPotential

-- TF002 Newton uniqueness, sharing the radial setup with TF006.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.NewtonRadial

def angularFactor (N : ℕ) : ℝ :=
  2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2)

theorem angularFactor_pos {N : ℕ} (hN : 3 ≤ N) : 0 < angularFactor N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (half_pos hNr))

theorem rieszConstant_eq_newton {N : ℕ} (hN : 3 ≤ N) :
    rieszConstant N 2 = 1 / (((N : ℝ) - 2) * angularFactor N) := by
  have hNr : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have hx : 0 < ((N : ℝ) - 2) / 2 := by linarith
  have hg : 0 < Real.Gamma (((N : ℝ) - 2) / 2) := Real.Gamma_pos_of_pos hx
  have hp : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have he : ((N : ℝ) - 2) / 2 + 1 = (N : ℝ) / 2 := by ring
  have hgamma : Real.Gamma ((N : ℝ) / 2) =
      (((N : ℝ) - 2) / 2) * Real.Gamma (((N : ℝ) - 2) / 2) := by
    simpa only [he] using Real.Gamma_add_one hx.ne'
  simp only [rieszConstant, angularFactor, Real.rpow_two]
  norm_num only [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, pow_two, mul_one]
  rw [hgamma]
  field_simp [hp.ne', hg.ne', hx.ne', (sub_pos.mpr hNr).ne'] <;> ring

theorem rieszKernel_eq_newton {N : ℕ} (hN : 3 ≤ N) {x : Space N} (hx : x ≠ 0) :
    rieszKernel N 2 x = ‖x‖ ^ (2 - (N : ℝ)) /
      (((N : ℝ) - 2) * angularFactor N) := by
  rw [rieszKernel_eq_of_ne_zero N 2 hx, rieszConstant_eq_newton hN]
  ring

def radialMass (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, s ^ ((N : ℝ) - 1) * rho s

def radialTail (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Ioi r, s * rho s

def radialPotential (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r ^ (2 - (N : ℝ)) * radialMass N rho r + radialTail rho r) / ((N : ℝ) - 2)

def radialSlope (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  -radialMass N rho r * r ^ (1 - (N : ℝ))

private theorem intervalIntegrable_of_positive_tail {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable f volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
    (hf.mono_set Ioc_subset_Ioi_self)

theorem radialMass_continuousAt {N : ℕ} {rho : ℝ → ℝ}
    (hi : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) : ContinuousAt (radialMass N rho) r := by
  let g : ℝ → ℝ := (Ioi 0).indicator (fun s => s ^ ((N : ℝ) - 1) * rho s)
  have hg : Integrable g := hi.integrable_indicator measurableSet_Ioi
  apply (hg.continuous_primitive 0).continuousAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  change (∫ s in (0 : ℝ)..t, s ^ ((N : ℝ) - 1) * rho s) = ∫ s in (0 : ℝ)..t, g s
  apply intervalIntegral.integral_congr_ae
  exact Eventually.of_forall (fun s hs => by
    have hs' : s ∈ Ioc (0 : ℝ) t := by simpa only [uIoc_of_le ht0.le] using hs
    have hs0 : s ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hs'.1
    simp only [g, indicator_of_mem hs0])

theorem radialSlope_continuousAt {N : ℕ} {rho : ℝ → ℝ}
    (hi : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) : ContinuousAt (radialSlope N rho) r :=
  (radialMass_continuousAt hi hr).neg.mul
    (continuousAt_id.rpow_const (Or.inl hr.ne'))

theorem radialSlope_eq_quotient {N : ℕ} {rho : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    radialSlope N rho r = -radialMass N rho r / r ^ ((N : ℝ) - 1) := by
  have he : 1 - (N : ℝ) = -((N : ℝ) - 1) := by ring
  rw [radialSlope, he, Real.rpow_neg hr.le, div_eq_mul_inv]

theorem radialMass_hasDerivAt {N : ℕ} {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hi : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialMass N rho) (r ^ ((N : ℝ) - 1) * rho r) r := by
  have hwmeas : Measurable (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) :=
    (measurable_id.pow measurable_const).mul hmeas
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_positive_tail hi hr)
    hwmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
    ((continuousAt_id.rpow_const (Or.inl hr.ne')).mul hcont)

theorem radialTail_hasDerivAt {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hi : IntegrableOn (fun s => s * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialTail rho) (-(r * rho r)) r := by
  have hm : Measurable (fun s : ℝ => s * rho s) := measurable_id.mul hmeas
  have hd := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_positive_tail hi hr)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter (continuousAt_id.mul hcont)
  have hdt : HasDerivAt
      (fun t => (∫ s in Ioi (0 : ℝ), s * rho s) - ∫ s in (0 : ℝ)..t, s * rho s)
      (-(r * rho r)) r := by
    have hsub :=
      (hasDerivAt_const r (∫ s in Ioi (0 : ℝ), s * rho s)).sub hd
    change HasDerivAt
      (fun t => (∫ s in Ioi (0 : ℝ), s * rho s) - ∫ s in (0 : ℝ)..t, s * rho s)
      (0 - r * rho r) r at hsub
    simpa only [zero_sub] using hsub
  apply hdt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hid := intervalIntegral.integral_Ioi_sub_Ioi hi ht0.le
  change (∫ s in Ioi t, s * rho s) =
    (∫ s in Ioi (0 : ℝ), s * rho s) - ∫ s in (0 : ℝ)..t, s * rho s
  linarith only [hid]

theorem radialPotential_hasDerivAt {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialPotential N rho) (radialSlope N rho r) r := by
  have hNr : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have he : (2 - (N : ℝ)) - 1 = 1 - (N : ℝ) := by ring
  have hp : HasDerivAt (fun t : ℝ => t ^ (2 - (N : ℝ)))
      ((2 - (N : ℝ)) * r ^ (1 - (N : ℝ))) r := by
    simpa only [he] using Real.hasDerivAt_rpow_const (x := r) (p := 2 - (N : ℝ)) (Or.inl hr.ne')
  have hcancel : r ^ (2 - (N : ℝ)) * r ^ ((N : ℝ) - 1) = r := by
    rw [← Real.rpow_add hr]
    have he' : (2 - (N : ℝ)) + ((N : ℝ) - 1) = 1 := by ring
    rw [he', Real.rpow_one]
  have hd := ((hp.mul (radialMass_hasDerivAt hmeas hmass hr hcont)).add
    (radialTail_hasDerivAt hmeas htail hr hcont)).div_const ((N : ℝ) - 2)
  apply hd.congr_deriv
  change (((2 - (N : ℝ)) * r ^ (1 - (N : ℝ))) * radialMass N rho r +
      r ^ (2 - (N : ℝ)) * (r ^ ((N : ℝ) - 1) * rho r) - r * rho r) / ((N : ℝ) - 2) =
    -radialMass N rho r * r ^ (1 - (N : ℝ))
  rw [← mul_assoc (r ^ (2 - (N : ℝ))), hcancel]
  field_simp [(sub_pos.mpr hNr).ne'] <;> ring

theorem radialSlope_hasDerivAt {N : ℕ} {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialSlope N rho)
      (-((N : ℝ) - 1) / r * radialSlope N rho r - rho r) r := by
  have he : (1 - (N : ℝ)) - 1 = -(N : ℝ) := by ring
  have hp : HasDerivAt (fun t : ℝ => t ^ (1 - (N : ℝ)))
      ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) r := by
    simpa only [he] using Real.hasDerivAt_rpow_const (x := r) (p := 1 - (N : ℝ)) (Or.inl hr.ne')
  have hcancel : r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr]
    have he' : ((N : ℝ) - 1) + (1 - (N : ℝ)) = 0 := by ring
    rw [he', Real.rpow_zero]
  have hcd : r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) = rho r := by
    calc
      _ = (r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) * rho r := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hdiv : r ^ (1 - (N : ℝ)) / r = r ^ (-(N : ℝ)) := by
    calc
      _ = r ^ ((1 - (N : ℝ)) - 1) := by
        simpa only [Real.rpow_one] using (Real.rpow_sub hr (1 - (N : ℝ)) 1).symm
      _ = _ := by rw [he]
  apply ((radialMass_hasDerivAt hmeas hmass hr hcont).neg.mul hp).congr_deriv
  change -(r ^ ((N : ℝ) - 1) * rho r) * r ^ (1 - (N : ℝ)) +
      (-radialMass N rho r) * ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) =
    -((N : ℝ) - 1) / r * (-radialMass N rho r * r ^ (1 - (N : ℝ))) - rho r
  calc
    _ = -(r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) +
        radialMass N rho r * ((1 - (N : ℝ)) * r ^ (-(N : ℝ)))) := by ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * r ^ (-(N : ℝ)) := by rw [hcd]; ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * (r ^ (1 - (N : ℝ)) / r) := by rw [hdiv]
    _ = _ := by simp only [div_eq_mul_inv]; ring

theorem radial_ode {N : ℕ} {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    deriv (radialSlope N rho) r + ((N : ℝ) - 1) / r * radialSlope N rho r + rho r = 0 := by
  rw [(radialSlope_hasDerivAt hmeas hmass hr hcont).deriv]
  ring

theorem radialPotential_deriv {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    deriv (radialPotential N rho) r = -radialMass N rho r / r ^ ((N : ℝ) - 1) := by
  rw [(radialPotential_hasDerivAt hN hmeas hmass htail hr hcont).deriv,
    radialSlope_eq_quotient hr]

end TfcTf000.NewtonRadial
end

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped RealInnerProductSpace Topology

namespace TfcTf000.NewtonHarmonic

private def realInnerMap (N : ℕ) : Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  innerSL ℝ

def normPowerGradient (N : ℕ) (p : ℝ) (x : Space N) : Space N →L[ℝ] ℝ :=
  (p * ‖x‖ ^ (p - 2)) • innerSL ℝ x

def normPowerHessian (N : ℕ) (p : ℝ) (x : Space N) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  (p * ‖x‖ ^ (p - 2)) • (realInnerMap N) +
    ((p * (p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x).smulRight (innerSL ℝ x)

theorem normPower_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space N => ‖y‖ ^ p) (normPowerGradient N p x) x := by
  unfold normPowerGradient
  convert! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p / 2) (Or.inl (by simp [hx])) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _),
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

theorem normPower_fderiv {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    fderiv ℝ (fun y : Space N => ‖y‖ ^ p) x = normPowerGradient N p x :=
  (normPower_hasFDerivAt hx).fderiv

theorem normPowerGradient_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (normPowerGradient N p) (normPowerHessian N p x) x := by
  have hc : HasFDerivAt (fun y : Space N => p * ‖y‖ ^ (p - 2))
      ((p * (p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x) x := by
    apply ((normPower_hasFDerivAt (p := p - 2) hx).const_mul p).congr_fderiv
    ext v
    simp only [normPowerGradient, smul_apply, smul_eq_mul]
    ring_nf
  have h := hc.smul
    (realInnerMap N).hasFDerivAt
  change HasFDerivAt (normPowerGradient N p) (normPowerHessian N p x) x at h
  exact h

theorem normPower_fderiv_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fderiv ℝ (fun y : Space N => ‖y‖ ^ p)) (normPowerHessian N p x) x := by
  apply (normPowerGradient_hasFDerivAt hx).congr_of_eventuallyEq
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := by
    exact isOpen_ne.mem_nhds hx
  filter_upwards [hne] with y hy
  exact normPower_fderiv hy

theorem normPower_iteratedFDeriv_two {N : ℕ} {p : ℝ} {x : Space N}
    (hx : x ≠ 0) (v w : Space N) :
    iteratedFDeriv ℝ 2 (fun y : Space N => ‖y‖ ^ p) x ![v, w] =
      p * ‖x‖ ^ (p - 2) * ⟪v, w⟫ +
        p * (p - 2) * ‖x‖ ^ (p - 4) * (⟪x, v⟫ * ⟪x, w⟫) := by
  rw [iteratedFDeriv_two_apply, (normPower_fderiv_hasFDerivAt hx).fderiv]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    normPowerHessian, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  change p * ‖x‖ ^ (p - 2) * ⟪v, w⟫ +
      (p * (p - 2) * ‖x‖ ^ (p - 4) * ⟪x, v⟫) * ⟪x, w⟫ = _
  ring

theorem laplacian_normPower {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    Δ (fun y : Space N => ‖y‖ ^ p) x = p * (p + (N : ℝ) - 2) * ‖x‖ ^ (p - 2) := by
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hdiag : ∀ i : Fin N, ⟪b i, b i⟫ = (1 : ℝ) := by
    intro i
    simpa only [ite_true] using (orthonormal_iff_ite.mp b.orthonormal i i)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [normPower_iteratedFDeriv_two hx, hdiag, mul_one, ← sq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, b.sum_sq_inner_left]
  have hp : ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hx)]
    congr 1
    ring
  calc
    (N : ℝ) * (p * ‖x‖ ^ (p - 2)) +
        p * (p - 2) * ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 =
      (N : ℝ) * p * ‖x‖ ^ (p - 2) +
        p * (p - 2) * (‖x‖ ^ (p - 4) * ‖x‖ ^ 2) := by ring
    _ = (N : ℝ) * p * ‖x‖ ^ (p - 2) + p * (p - 2) * ‖x‖ ^ (p - 2) := by rw [hp]
    _ = _ := by ring

theorem normPower_contDiffAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : Space N => ‖y‖ ^ p) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

theorem newtonPower_harmonicAt {N : ℕ} {x : Space N} (hx : x ≠ 0) :
    HarmonicAt (fun y : Space N => ‖y‖ ^ (2 - (N : ℝ))) x := by
  refine ⟨normPower_contDiffAt hx, ?_⟩
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  filter_upwards [hne] with y hy
  simp only [laplacian_normPower hy, sub_add_cancel, sub_self, mul_zero, zero_mul,
    Pi.zero_apply]

theorem rieszKernel_harmonicAt {N : ℕ} (hN : 3 ≤ N) {x : Space N} (hx : x ≠ 0) :
    HarmonicAt (rieszKernel N 2) x := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have h := (newtonPower_harmonicAt hx).const_smul (c := rieszConstant N 2)
  change HarmonicAt (fun y : Space N => rieszConstant N 2 * ‖y‖ ^ (2 - (N : ℝ))) x at h
  rw [rieszKernel_eq_norm_rpow hNr]
  exact h

theorem rieszKernel_harmonicOn_punctured {N : ℕ} (hN : 3 ≤ N) :
    HarmonicOnNhd (rieszKernel N 2) ({(0 : Space N)}ᶜ) := by
  intro x hx
  apply rieszKernel_harmonicAt hN
  simpa only [mem_compl_iff, mem_singleton_iff] using hx

end TfcTf000.NewtonHarmonic
end

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.NewtonRepresentation

open TfcTf000.NewtonRadial TfcTf000.SmallSetInteraction

abbrev UnitSphere (N : ℕ) := Metric.sphere (0 : Space N) 1

def angularMeasure (N : ℕ) : Measure (UnitSphere N) :=
  (lebesgue N).toSphere

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def polarIntegrand (N : ℕ) (f : Profile N) : UnitSphere N × Ioi (0 : ℝ) → ℝ :=
  f ∘ Subtype.val ∘ (homeomorphUnitSphereProd (Space N)).symm

theorem polarIntegrand_apply (N : ℕ) (f : Profile N)
    (θ : UnitSphere N) (s : Ioi (0 : ℝ)) :
    polarIntegrand N f (θ, s) = f (s.1 • θ.1) := by
  simp only [polarIntegrand, Function.comp_def, homeomorphUnitSphereProd_symm_apply_coe]

theorem polar_integrable {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    Integrable (polarIntegrand N f)
      ((angularMeasure N).prod (Measure.volumeIoiPow (N - 1))) := by
  let : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hsub : Integrable (fun y : ({(0 : Space N)}ᶜ : Set (Space N)) => f y)
      ((lebesgue N).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.restrict
  have h := ((lebesgue N).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (homeomorphUnitSphereProd (Space N)).measurableEmbedding
    (g := polarIntegrand N f)).mp
      (by simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply] using hsub)
  simpa only [angularMeasure, Space, finrank_euclideanSpace, Fintype.card_fin] using h

private theorem integral_positive_radius (n : ℕ) (g : ℝ → ℝ) :
    (∫ s : Ioi (0 : ℝ), g s ∂Measure.volumeIoiPow n) =
      ∫ s in Ioi (0 : ℝ), s ^ n * g s := by
  unfold Measure.volumeIoiPow
  change (∫ s : Ioi (0 : ℝ), g s
      ∂(volume.comap Subtype.val).withDensity
        (fun s => (Real.toNNReal (s.1 ^ n) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const n).real_toNNReal]
  calc
    (∫ s : Ioi (0 : ℝ), Real.toNNReal (s.1 ^ n) • g s
        ∂volume.comap Subtype.val) =
        ∫ s : Ioi (0 : ℝ), s.1 ^ n * g s ∂volume.comap Subtype.val := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun s => by
        change Real.toNNReal (s.1 ^ n) • g s.1 = s.1 ^ n * g s.1
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg s.2.out.le n), smul_eq_mul])
    _ = _ := integral_subtype_comap measurableSet_Ioi (fun s => s ^ n * g s)

private theorem integrable_positive_radius_iff (n : ℕ) {g : ℝ → ℝ} :
    Integrable (fun s : Ioi (0 : ℝ) => g s) (Measure.volumeIoiPow n) ↔
      IntegrableOn (fun s => s ^ n * g s) (Ioi (0 : ℝ)) := by
  unfold Measure.volumeIoiPow
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_subtype_coe.pow_const n).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  apply integrable_congr
  exact Eventually.of_forall (fun s => by
    simp only [Function.comp_def, ENNReal.toReal_ofReal (pow_nonneg s.2.out.le n), smul_eq_mul])

theorem polar_average_integrable {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    IntegrableOn (fun s => s ^ (N - 1) *
      ∫ θ : UnitSphere N, f (s • θ.1) ∂angularMeasure N) (Ioi (0 : ℝ)) := by
  apply (integrable_positive_radius_iff (N - 1)).mp
  simpa only [polarIntegrand_apply] using (polar_integrable hN hf).integral_prod_right

theorem integral_eq_polar {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    (∫ y, f y ∂lebesgue N) =
      ∫ s in Ioi (0 : ℝ), s ^ (N - 1) *
        ∫ θ : UnitSphere N, f (s • θ.1) ∂angularMeasure N := by
  let : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hprod := polar_integrable hN hf
  calc
    (∫ y, f y ∂lebesgue N) =
        ∫ y : ({(0 : Space N)}ᶜ : Set (Space N)), f y
          ∂(lebesgue N).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    _ = ∫ z, polarIntegrand N f z
          ∂(angularMeasure N).prod (Measure.volumeIoiPow (N - 1)) := by
      have h := (lebesgue N).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd (Space N)).measurableEmbedding (polarIntegrand N f)
      simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply,
        angularMeasure, Space, finrank_euclideanSpace, Fintype.card_fin] using h
    _ = ∫ s : Ioi (0 : ℝ),
          (∫ θ : UnitSphere N, f (s.1 • θ.1) ∂angularMeasure N)
          ∂Measure.volumeIoiPow (N - 1) := by
      simpa only [polarIntegrand_apply] using integral_prod_symm (polarIntegrand N f) hprod
    _ = _ := integral_positive_radius (N - 1)
      (fun s => ∫ θ : UnitSphere N, f (s • θ.1) ∂angularMeasure N)

theorem norm_positive_smul_sphere {N : ℕ} (θ : UnitSphere N) {s : ℝ} (hs : 0 < s) :
    ‖s • θ.1‖ = s := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hθ, mul_one]

def kernelShell (N : ℕ) (x : Space N) (s : ℝ) : ℝ :=
  ∫ θ : UnitSphere N, rieszKernel N 2 (x - s • θ.1) ∂angularMeasure N

theorem densityPotential_eq_polar {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N)) {x : Space N}
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    densityPotential N 2 (fun y => rho ‖y‖) x =
      ∫ s in Ioi (0 : ℝ), s ^ (N - 1) * (kernelShell N x s * rho s) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hrow := TfcTf000.PotentialRegularity.densityPotential_row_integrable
    (by omega : 1 ≤ N) (by norm_num : (0 : ℝ) < 2) hNr hrho hlocal
  change (∫ y, rieszKernel N 2 (x - y) * rho ‖y‖ ∂lebesgue N) = _
  rw [integral_eq_polar (by omega : 1 ≤ N) hrow]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hn : ∀ θ : UnitSphere N, ‖s • θ.1‖ = s :=
    fun θ => norm_positive_smul_sphere θ hs0
  congr 1
  simp only [hn, kernelShell, integral_mul_const]

theorem potential_eq_polar_of_ae_radial {params : Parameters} {u : Profile params.N}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) {rho : ℝ → ℝ}
    (hrep : absPow params.p u =ᵐ[lebesgue params.N] fun y => rho ‖y‖)
    (hrho : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N))
    {x : Space params.N}
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    potential params u x =
      ∫ s in Ioi (0 : ℝ), s ^ (params.N - 1) *
        (kernelShell params.N x s * rho s) := by
  calc
    potential params u x = densityPotential params.N 2 (fun y => rho ‖y‖) x := by
      unfold potential densityPotential
      rw [ha]
      apply integral_congr_ae
      filter_upwards [hrep] with y hy
      rw [hy]
    _ = _ := densityPotential_eq_polar hN hrho hlocal

theorem angularMeasure_mass {N : ℕ} (hN : 3 ≤ N) :
    (angularMeasure N).real univ = angularFactor N := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hg : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hNr)
  have hg1 : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsqrt : Real.sqrt Real.pi ^ N = Real.pi ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 1
    ring
  have hball : (lebesgue N).real (Metric.ball (0 : Space N) 1) =
      Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1) := by
    unfold Measure.real lebesgue
    rw [EuclideanSpace.volume_ball (Fin N)]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, hsqrt,
      ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg Real.pi_nonneg _) hg1.le)]
  rw [angularMeasure, Measure.toSphere_real_apply_univ]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin]
  rw [hball]
  unfold angularFactor
  rw [Real.Gamma_add_one (half_pos hNr).ne']
  field_simp [hNr.ne', hg.ne']

theorem kernelShell_origin {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s) :
    kernelShell N 0 s = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hn : ∀ θ : UnitSphere N, ‖s • θ.1‖ = s :=
    fun θ => norm_positive_smul_sphere θ hs
  unfold kernelShell
  simp only [rieszKernel_eq_norm_rpow hNr, zero_sub, norm_neg,
    hn]
  rw [integral_const, smul_eq_mul, angularMeasure_mass hN, rieszConstant_eq_newton hN]
  have hω := angularFactor_pos hN
  field_simp [hω.ne', (sub_pos.mpr hNr).ne']

theorem firstMoment_integrable {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N))
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball (0 : Space N) R → ‖rho ‖y‖‖ ≤ K) :
    IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hm : 0 < (N : ℝ) - 2 := sub_pos.mpr hNr
  have hrow := TfcTf000.PotentialRegularity.densityPotential_row_integrable
    (by omega : 1 ≤ N) (by norm_num : (0 : ℝ) < 2) hNr hrho hlocal
  have havg := polar_average_integrable (by omega : 1 ≤ N) hrow
  have hweighted : IntegrableOn (fun s => (s * rho s) / ((N : ℝ) - 2)) (Ioi 0) := by
    apply havg.congr_fun _ measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hn : ∀ θ : UnitSphere N, ‖s • θ.1‖ = s :=
      fun θ => norm_positive_smul_sphere θ hs0
    simp only [hn, integral_mul_const]
    change s ^ (N - 1) * (kernelShell N 0 s * rho s) =
      (s * rho s) / ((N : ℝ) - 2)
    rw [kernelShell_origin hN hs0]
    have he : ((N - 1 : ℕ) : ℝ) + (2 - (N : ℝ)) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      push_cast
      ring
    have hp : s ^ (N - 1) * s ^ (2 - (N : ℝ)) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs0, he, Real.rpow_one]
    calc
      s ^ (N - 1) * (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) * rho s) =
          (s ^ (N - 1) * s ^ (2 - (N : ℝ))) * (rho s / ((N : ℝ) - 2)) := by ring
      _ = s * (rho s / ((N : ℝ) - 2)) := by rw [hp]
      _ = (s * rho s) / ((N : ℝ) - 2) := by ring
  have hscaled := hweighted.const_mul ((N : ℝ) - 2)
  apply hscaled.congr
  exact Eventually.of_forall (fun s => by
    change ((N : ℝ) - 2) * ((s * rho s) / ((N : ℝ) - 2)) = s * rho s
    field_simp [hm.ne'])

theorem densityPotential_origin {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N))
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball (0 : Space N) R → ‖rho ‖y‖‖ ≤ K) :
    densityPotential N 2 (fun y => rho ‖y‖) 0 =
      (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) := by
  rw [densityPotential_eq_polar hN hrho hlocal, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  change s ^ (N - 1) * (kernelShell N 0 s * rho s) =
    (s * rho s) / ((N : ℝ) - 2)
  rw [kernelShell_origin hN hs0]
  have he : ((N - 1 : ℕ) : ℝ) + (2 - (N : ℝ)) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    ring
  have hp : s ^ (N - 1) * s ^ (2 - (N : ℝ)) = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs0, he, Real.rpow_one]
  calc
    s ^ (N - 1) * (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) * rho s) =
        (s ^ (N - 1) * s ^ (2 - (N : ℝ))) * (rho s / ((N : ℝ) - 2)) := by ring
    _ = s * (rho s / ((N : ℝ) - 2)) := by rw [hp]
    _ = (s * rho s) / ((N : ℝ) - 2) := by ring

end TfcTf000.NewtonRepresentation
end

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Laplacian Metric
open scoped Topology Convolution

namespace TfcTf000.NewtonShellHarmonic

open TfcTf000.NewtonRepresentation TfcTf000.NewtonHarmonic

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

private def angularAverage {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (s : ℝ) (g : Space N → F) (x : Space N) : F :=
  ∫ θ : UnitSphere N, g (x - s • θ.1) ∂angularMeasure N

private theorem angular_row_integrable {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Space N → F}
    (hg : Continuous g) (s : ℝ) (x : Space N) :
    Integrable (fun θ : UnitSphere N => g (x - s • θ.1)) (angularMeasure N) := by
  have hz : Continuous (fun θ : UnitSphere N => x - s • θ.1) :=
    continuous_const.sub (continuous_subtype_val.const_smul s)
  exact (hg.comp hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem angularAverage_hasFDerivAt {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : Space N → F} (hcg : HasCompactSupport g) (hg : ContDiff ℝ 1 g)
    (s : ℝ) (x : Space N) :
    HasFDerivAt (angularAverage s g)
      (∫ θ : UnitSphere N, fderiv ℝ g (x - s • θ.1) ∂angularMeasure N) x := by
  have hD : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (hcg.fderiv ℝ).exists_bound_of_continuous hD
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := univ) (bound := fun _ : UnitSphere N => C)
    (F := fun x θ => g (x - s • θ.1))
    (F' := fun x θ => fderiv ℝ g (x - s • θ.1)) (by simp)
  · exact Eventually.of_forall (fun y => (angular_row_integrable hg.continuous s y).aestronglyMeasurable)
  · exact angular_row_integrable hg.continuous s x
  · exact (angular_row_integrable hD s x).aestronglyMeasurable
  · exact Eventually.of_forall (fun θ y _ => hC (y - s • θ.1))
  · exact integrable_const C
  · apply Eventually.of_forall
    intro θ y _
    have h := ((hg.differentiable one_ne_zero) (y - s • θ.1)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const (s • θ.1))
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h

private theorem angularAverage_contDiff {N : ℕ} {g : Space N → ℝ}
    (hcg : HasCompactSupport g) (hg : ContDiff ℝ 2 g) (s : ℝ) :
    ContDiff ℝ 2 (angularAverage s g) := by
  let shift : UnitSphere N → Space N := fun θ => s • θ.1
  have hshift : Measurable shift := (continuous_subtype_val.const_smul s).measurable
  let μ : Measure (Space N) := (angularMeasure N).map shift
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map (angularMeasure N) shift
  have hf : LocallyIntegrable (fun _ : Space N => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).locallyIntegrable
  have hc := hcg.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hg
  have heq : ((fun _ : Space N => (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) =
      angularAverage s g := by
    funext x
    unfold convolution angularAverage
    simp only [ContinuousLinearMap.lsmul_apply, one_smul]
    exact integral_map_of_stronglyMeasurable hshift
      ((hg.continuous.comp (continuous_const.sub continuous_id)).stronglyMeasurable)
  rw [heq] at hc
  exact hc

private theorem angularAverage_laplacian {N : ℕ} {g : Space N → ℝ}
    (hcg : HasCompactSupport g) (hg : ContDiff ℝ 2 g) (s : ℝ) (x : Space N) :
    Δ (angularAverage s g) x =
      ∫ θ : UnitSphere N, Δ g (x - s • θ.1) ∂angularMeasure N := by
  classical
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hDg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ g)) := hDg.continuous_fderiv one_ne_zero
  have hint : Integrable
      (fun θ : UnitSphere N => fderiv ℝ (fderiv ℝ g) (x - s • θ.1)) (angularMeasure N) :=
    angular_row_integrable hD2 s x
  have hfirst : ∀ y : Space N, fderiv ℝ (angularAverage s g) y =
      ∫ θ : UnitSphere N, fderiv ℝ g (y - s • θ.1) ∂angularMeasure N :=
    fun y => (angularAverage_hasFDerivAt hcg hg1 s y).fderiv
  have hsecond : HasFDerivAt (fderiv ℝ (angularAverage s g))
      (∫ θ : UnitSphere N, fderiv ℝ (fderiv ℝ g) (x - s • θ.1) ∂angularMeasure N) x := by
    apply (angularAverage_hasFDerivAt (hcg.fderiv ℝ) hDg s x).congr_of_eventuallyEq
    exact Eventually.of_forall hfirst
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hint1 : ∀ i : Fin N, Integrable
      (fun θ : UnitSphere N => fderiv ℝ (fderiv ℝ g) (x - s • θ.1) (b i))
      (angularMeasure N) := fun i =>
    (ContinuousLinearMap.apply ℝ (Space N →L[ℝ] ℝ) (b i)).integrable_comp hint
  have hint2 : ∀ i : Fin N, Integrable
      (fun θ : UnitSphere N => fderiv ℝ (fderiv ℝ g) (x - s • θ.1) (b i) (b i))
      (angularMeasure N) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp (hint1 i)
  have happly : ∀ i : Fin N,
      (∫ θ : UnitSphere N, fderiv ℝ (fderiv ℝ g) (x - s • θ.1) ∂angularMeasure N) (b i) (b i) =
        ∫ θ : UnitSphere N, fderiv ℝ (fderiv ℝ g) (x - s • θ.1) (b i) (b i)
          ∂angularMeasure N := by
    intro i
    rw [ContinuousLinearMap.integral_apply hint (b i),
      ContinuousLinearMap.integral_apply (hint1 i) (b i)]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (angularAverage s g) b]
  simp only [iteratedFDeriv_two_apply, hsecond.fderiv, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, happly]
  rw [← integral_finsetSum Finset.univ (fun i _ => hint2 i)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
  simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem exists_compact_kernel_extension {N : ℕ} (hN : 3 ≤ N)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ g : Space N → ℝ, HasCompactSupport g ∧ ContDiff ℝ 2 g ∧
      ∀ z : Space N, a < ‖z‖ → ‖z‖ < b → g z = rieszKernel N 2 z := by
  have hb : 0 < b := ha.trans hab
  let inner : ContDiffBump (0 : Space N) :=
    ⟨a / 2, a, by positivity, by linarith⟩
  let outer : ContDiffBump (0 : Space N) :=
    ⟨b, b + 1, hb, by linarith⟩
  let g : Space N → ℝ := fun z => outer z * ((1 - inner z) * rieszKernel N 2 z)
  refine ⟨g, outer.hasCompactSupport.mul_right, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Space N => (0 : ℝ)) 0).congr_of_eventuallyEq
      filter_upwards [inner.eventuallyEq_one] with y hy
      change inner y = 1 at hy
      simp only [g, hy, sub_self, zero_mul, mul_zero]
    · exact outer.contDiffAt.mul
        ((contDiffAt_const.sub inner.contDiffAt).mul (rieszKernel_harmonicAt hN hz).1)
  · intro z hza hzb
    have ho : outer z = 1 := outer.one_of_mem_closedBall (by
      change z ∈ closedBall (0 : Space N) b
      simpa only [mem_closedBall, dist_zero_right] using hzb.le)
    have hi : inner z = 0 := inner.zero_of_le_dist (by
      change a ≤ dist z (0 : Space N)
      simpa only [dist_zero_right] using hza.le)
    simp only [g, ho, hi, sub_zero, one_mul]

private theorem exists_local_kernel_extension {N : ℕ} (hN : 3 ≤ N)
    {x₀ : Space N} {s : ℝ} (hs : 0 < s) (hxs : ‖x₀‖ ≠ s) :
    ∃ δ > 0, ∃ g : Space N → ℝ, HasCompactSupport g ∧ ContDiff ℝ 2 g ∧
      ∀ x ∈ ball x₀ δ, ∀ θ : UnitSphere N,
        x - s • θ.1 ≠ 0 ∧ g =ᶠ[𝓝 (x - s • θ.1)] rieszKernel N 2 := by
  let d : ℝ := |‖x₀‖ - s|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxs)
  let δ : ℝ := d / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdδ : d = 4 * δ := by dsimp [δ]; ring
  let R : ℝ := ‖x₀‖ + s + δ + 1
  have hδR : δ < R := by dsimp [R]; linarith [norm_nonneg x₀]
  obtain ⟨g, hcg, hg, hga⟩ := exists_compact_kernel_extension hN hδ hδR
  refine ⟨δ, hδ, g, hcg, hg, ?_⟩
  intro x hx θ
  have hxδ : ‖x - x₀‖ < δ := mem_ball_iff_norm.mp hx
  have hnθ : ‖s • θ.1‖ = s := norm_positive_smul_sphere θ hs
  have hgap : d ≤ ‖x₀ - s • θ.1‖ := by
    simpa only [d, hnθ] using (abs_norm_sub_norm_le x₀ (s • θ.1))
  have htriangle : ‖x₀ - s • θ.1‖ ≤ ‖x - x₀‖ + ‖x - s • θ.1‖ := by
    calc
      ‖x₀ - s • θ.1‖ = ‖(x₀ - x) + (x - s • θ.1)‖ := by congr 1; abel
      _ ≤ ‖x₀ - x‖ + ‖x - s • θ.1‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + ‖x - s • θ.1‖ := by rw [norm_sub_rev x₀ x]
  have hlo : δ < ‖x - s • θ.1‖ := by linarith
  have hxnorm : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
    calc
      ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
  have hupper : ‖x - s • θ.1‖ ≤ ‖x‖ + s := by
    simpa only [hnθ] using (norm_sub_le x (s • θ.1))
  have hhi : ‖x - s • θ.1‖ < R := by dsimp [R]; linarith
  refine ⟨norm_pos_iff.mp (hδ.trans hlo), ?_⟩
  have hlon : ∀ᶠ z : Space N in 𝓝 (x - s • θ.1), δ < ‖z‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hlo
  have hhin : ∀ᶠ z : Space N in 𝓝 (x - s • θ.1), ‖z‖ < R :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hhi
  filter_upwards [hlon, hhin] with z hzl hzh
  exact hga z hzl hzh

theorem kernelShell_harmonicAt {N : ℕ} (hN : 3 ≤ N) {x : Space N} {s : ℝ}
    (hs : 0 < s) (hxs : ‖x‖ ≠ s) : HarmonicAt (fun y : Space N => kernelShell N y s) x := by
  obtain ⟨δ, hδ, g, hcg, hg, hlocal⟩ := exists_local_kernel_extension hN hs hxs
  have heq : (fun y : Space N => kernelShell N y s) =ᶠ[𝓝 x] angularAverage s g := by
    filter_upwards [ball_mem_nhds x hδ] with y hy
    unfold kernelShell angularAverage
    apply integral_congr_ae
    exact Eventually.of_forall (fun θ => (hlocal y hy θ).2.eq_of_nhds.symm)
  have hzero : Δ (angularAverage s g) =ᶠ[𝓝 x] 0 := by
    filter_upwards [ball_mem_nhds x hδ] with y hy
    rw [angularAverage_laplacian hcg hg s y]
    change (∫ θ : UnitSphere N, Δ g (y - s • θ.1) ∂angularMeasure N) = 0
    calc
      _ = ∫ _ : UnitSphere N, (0 : ℝ) ∂angularMeasure N := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro θ
        obtain ⟨hne, hsame⟩ := hlocal y hy θ
        have hh : HarmonicAt g (y - s • θ.1) :=
          (harmonicAt_congr_nhds hsame).mpr (rieszKernel_harmonicAt hN hne)
        exact hh.2.eq_of_nhds
      _ = 0 := by simp only [integral_zero]
  exact (harmonicAt_congr_nhds heq).mpr ⟨(angularAverage_contDiff hcg hg s).contDiffAt, hzero⟩

theorem kernelShell_harmonicOn_offshell {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s) :
    HarmonicOnNhd (fun y : Space N => kernelShell N y s) {x : Space N | ‖x‖ ≠ s} := by
  intro x hx
  exact kernelShell_harmonicAt hN hs hx

end TfcTf000.NewtonShellHarmonic
end

noncomputable section

open Set MeasureTheory
open scoped Pointwise Topology

namespace TfcTf000.NewtonAngular

open TfcTf000.NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

def sphereMap {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N) : UnitSphere N ≃ₜ UnitSphere N :=
  e.toHomeomorph.subtype (fun x => by
    simp only [Metric.mem_sphere, dist_zero_right]
    change (‖x‖ = 1) ↔ (‖e x‖ = 1)
    rw [e.norm_map])

theorem sphereMap_apply_coe {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (θ : UnitSphere N) : (sphereMap e θ).1 = e θ.1 := rfl

theorem sphereMap_symm_apply_coe {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (θ : UnitSphere N) : ((sphereMap e).symm θ).1 = e.symm θ.1 := rfl

private theorem angularCone_preimage {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (S : Set (UnitSphere N)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMap e ⁻¹' S)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, y, hy, hxy⟩ := Set.mem_smul.mp hx
    obtain ⟨θ, hθ, rfl⟩ := hy
    rw [← hxy]
    change e (r • θ.1) ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' S)
    rw [e.map_smul]
    apply Set.smul_mem_smul hr
    exact ⟨sphereMap e θ, hθ, sphereMap_apply_coe e θ⟩
  · intro hx
    obtain ⟨r, hr, y, hy, hxy⟩ := Set.mem_smul.mp hx
    obtain ⟨θ, hθ, rfl⟩ := hy
    apply Set.mem_smul.mpr
    refine ⟨r, hr, e.symm θ.1, ?_, ?_⟩
    · refine ⟨(sphereMap e).symm θ, ?_, sphereMap_symm_apply_coe e θ⟩
      change sphereMap e ((sphereMap e).symm θ) ∈ S
      simpa only [Homeomorph.apply_symm_apply] using hθ
    · apply e.injective
      simpa only [e.map_smul, e.apply_symm_apply] using hxy

theorem sphereMap_measurePreserving {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N) :
    MeasurePreserving (sphereMap e) (angularMeasure N) (angularMeasure N) := by
  refine ⟨(sphereMap e).measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply (sphereMap e).measurable hS]
  change (lebesgue N).toSphere (sphereMap e ⁻¹' S) = (lebesgue N).toSphere S
  rw [Measure.toSphere_apply' _ ((sphereMap e).measurable hS),
    Measure.toSphere_apply' _ hS, angularCone_preimage]
  have he : MeasurePreserving e (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact e.measurePreserving
  rw [he.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding]

theorem angular_integral_comp {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (f : UnitSphere N → ℝ) :
    (∫ θ, f (sphereMap e θ) ∂angularMeasure N) = ∫ θ, f θ ∂angularMeasure N :=
  (sphereMap_measurePreserving e).integral_comp (sphereMap e).measurableEmbedding f

theorem kernel_isometry {N : ℕ} (hN : 3 ≤ N) (e : Space N ≃ₗᵢ[ℝ] Space N)
    (x : Space N) : rieszKernel N 2 (e x) = rieszKernel N 2 x := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  rw [rieszKernel_eq_norm_rpow hNr]
  simp only [e.norm_map]

theorem kernelShell_isometry {N : ℕ} (hN : 3 ≤ N) (e : Space N ≃ₗᵢ[ℝ] Space N)
    (x : Space N) (s : ℝ) : kernelShell N (e x) s = kernelShell N x s := by
  unfold kernelShell
  rw [← angular_integral_comp e (fun θ => rieszKernel N 2 (e x - s • θ.1))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun θ => by
    change rieszKernel N 2 (e x - s • (sphereMap e θ).1) = rieszKernel N 2 (x - s • θ.1)
    rw [sphereMap_apply_coe, ← e.map_smul, ← e.map_sub, kernel_isometry hN e])

theorem kernelShell_eq_of_norm_eq {N : ℕ} (hN : 3 ≤ N) {x y : Space N}
    (hxy : ‖x‖ = ‖y‖) (s : ℝ) : kernelShell N x s = kernelShell N y s := by
  let e : Space N ≃ₗᵢ[ℝ] Space N := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have he : e x = y := Submodule.reflection_sub hxy
  calc
    kernelShell N x s = kernelShell N (e x) s := (kernelShell_isometry hN e x s).symm
    _ = kernelShell N y s := by rw [he]

theorem shell_integrand_continuous {N : ℕ} (hN : 3 ≤ N) {x : Space N}
    {s : ℝ} (hs : 0 < s) (hxs : ‖x‖ ≠ s) :
    Continuous (fun θ : UnitSphere N => rieszKernel N 2 (x - s • θ.1)) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hne : ∀ θ : UnitSphere N, x - s • θ.1 ≠ 0 := by
    intro θ hθ
    apply hxs
    rw [sub_eq_zero.mp hθ, norm_positive_smul_sphere θ hs]
  have hz : Continuous (fun θ : UnitSphere N => x - s • θ.1) :=
    continuous_const.sub (continuous_subtype_val.const_smul s)
  have hp : Continuous (fun θ : UnitSphere N =>
      ‖x - s • θ.1‖ ^ (2 - (N : ℝ))) :=
    hz.norm.rpow_const (fun θ => Or.inl (norm_ne_zero_iff.mpr (hne θ)))
  have heq : (fun θ : UnitSphere N => rieszKernel N 2 (x - s • θ.1)) =
      fun θ : UnitSphere N => rieszConstant N 2 * ‖x - s • θ.1‖ ^ (2 - (N : ℝ)) := by
    funext θ
    exact congrFun (rieszKernel_eq_norm_rpow hNr) (x - s • θ.1)
  rw [heq]
  exact hp.const_mul (rieszConstant N 2)

theorem shell_integrand_integrable {N : ℕ} (hN : 3 ≤ N) {x : Space N}
    {s : ℝ} (hs : 0 < s) (hxs : ‖x‖ ≠ s) :
    Integrable (fun θ : UnitSphere N => rieszKernel N 2 (x - s • θ.1)) (angularMeasure N) :=
  (shell_integrand_continuous hN hs hxs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end TfcTf000.NewtonAngular
end

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.NewtonRadialHarmonic

open TfcTf000.NewtonRepresentation TfcTf000.NewtonHarmonic TfcTf000.NewtonAngular TfcTf000.NewtonShellHarmonic

private def radialGradient (N : ℕ) (w : ℝ → ℝ) (x : Space N) : Space N →L[ℝ] ℝ :=
  deriv w ‖x‖ • normPowerGradient N 1 x

private def radialHessian (N : ℕ) (w : ℝ → ℝ) (x : Space N) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  deriv w ‖x‖ • normPowerHessian N 1 x +
    (deriv (deriv w) ‖x‖ • normPowerGradient N 1 x).smulRight (normPowerGradient N 1 x)

private theorem norm_hasFDerivAt {N : ℕ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space N => ‖y‖) (normPowerGradient N 1 x) x := by
  simpa only [Real.rpow_one] using (normPower_hasFDerivAt (p := 1) hx)

private theorem radial_hasFDerivAt {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : DifferentiableAt ℝ w ‖x‖) :
    HasFDerivAt (fun y : Space N => w ‖y‖) (radialGradient N w x) x := by
  simpa only [Function.comp_def, radialGradient] using
    (hw.hasDerivAt.comp_hasFDerivAt x (norm_hasFDerivAt hx))

private theorem radial_fderiv_hasFDerivAt {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : ContDiffAt ℝ 2 w ‖x‖) :
    HasFDerivAt (fderiv ℝ (fun y : Space N => w ‖y‖)) (radialHessian N w x) x := by
  have hwd : ContDiffAt ℝ 1 (deriv w) ‖x‖ := hw.derivWithin (by norm_num)
  have ha : HasFDerivAt (fun y : Space N => deriv w ‖y‖)
      (deriv (deriv w) ‖x‖ • normPowerGradient N 1 x) x := by
    simpa only [Function.comp_def] using
      (hwd.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt x (norm_hasFDerivAt hx)
  have h := ha.smul (normPowerGradient_hasFDerivAt (p := 1) hx)
  change HasFDerivAt (radialGradient N w) (radialHessian N w x) x at h
  apply h.congr_of_eventuallyEq
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  have hnormcont : ContinuousAt (fun y : Space N => ‖y‖) x := continuous_norm.continuousAt
  have hwnear : ∀ᶠ y : Space N in 𝓝 x, ContDiffAt ℝ 2 w ‖y‖ :=
    hnormcont.eventually (hw.eventually (by simp))
  filter_upwards [hne, hwnear] with y hy hwy
  exact (radial_hasFDerivAt hy (hwy.differentiableAt two_ne_zero)).fderiv

private theorem radial_laplacian {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : ContDiffAt ℝ 2 w ‖x‖) :
    Δ (fun y : Space N => w ‖y‖) x =
      deriv (deriv w) ‖x‖ + ((N : ℝ) - 1) / ‖x‖ * deriv w ‖x‖ := by
  classical
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hG : ∀ v : Space N, normPowerGradient N 1 x v = ‖x‖⁻¹ * ⟪x, v⟫ := by
    intro v
    change (1 * ‖x‖ ^ ((1 : ℝ) - 2)) * ⟪x, v⟫ = _
    simp only [one_mul, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  have htraceG : (∑ i : Fin N, (normPowerGradient N 1 x (b i)) ^ 2) = (1 : ℝ) := by
    simp only [hG, mul_pow]
    rw [← Finset.mul_sum, b.sum_sq_inner_left, ← mul_pow, inv_mul_cancel₀ hnorm]
    norm_num
  have htraceH : (∑ i : Fin N, normPowerHessian N 1 x (b i) (b i)) =
      ((N : ℝ) - 1) * ‖x‖⁻¹ := by
    have h := laplacian_normPower (p := 1) hx
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b] at h
    simp only [iteratedFDeriv_two_apply, (normPower_fderiv_hasFDerivAt (p := 1) hx).fderiv,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    simpa only [one_mul, show (1 : ℝ) + (N : ℝ) - 2 = (N : ℝ) - 1 by ring,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] using h
  have hdiag : ∀ i : Fin N, radialHessian N w x (b i) (b i) =
      deriv w ‖x‖ * normPowerHessian N 1 x (b i) (b i) +
        deriv (deriv w) ‖x‖ * (normPowerGradient N 1 x (b i)) ^ 2 := by
    intro i
    simp only [radialHessian, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, (radial_fderiv_hasFDerivAt hx hw).fderiv,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htraceH, htraceG]
  simp only [div_eq_mul_inv, mul_one]
  ring

def shellProfile {N : ℕ} (s : ℝ) (θ : UnitSphere N) (r : ℝ) : ℝ :=
  kernelShell N (r • θ.1) s

theorem kernelShell_eq_shellProfile {N : ℕ} (hN : 3 ≤ N) (s : ℝ)
    (θ : UnitSphere N) (x : Space N) :
    kernelShell N x s = shellProfile s θ ‖x‖ := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  change kernelShell N x s = kernelShell N (‖x‖ • θ.1) s
  apply kernelShell_eq_of_norm_eq hN (s := s)
  simp only [norm_smul, Real.norm_eq_abs, abs_norm, hθ, mul_one]

theorem shellProfile_contDiffAt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r ≠ s) (θ : UnitSphere N) :
    ContDiffAt ℝ 2 (shellProfile s θ) r := by
  have hx : ‖r • θ.1‖ ≠ s := by
    rw [norm_positive_smul_sphere θ hr]
    exact hrs
  have hspace : ContDiffAt ℝ 2 (fun x : Space N => kernelShell N x s) (r • θ.1) :=
    (kernelShell_harmonicAt hN hs hx).1
  have hline : ContDiffAt ℝ 2 (fun t : ℝ => t • θ.1) r := by
    exact (contDiffAt_id : ContDiffAt ℝ 2 (fun t : ℝ => t) r).smul_const θ.1
  have hcomp := hspace.comp r hline
  change ContDiffAt ℝ 2 (shellProfile s θ) r at hcomp
  exact hcomp

theorem shellProfile_ode {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r ≠ s) (θ : UnitSphere N) :
    deriv (deriv (shellProfile s θ)) r + ((N : ℝ) - 1) / r * deriv (shellProfile s θ) r = 0 := by
  have hn : ‖r • θ.1‖ = r := norm_positive_smul_sphere θ hr
  have hx : r • θ.1 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  have hxsh : ‖r • θ.1‖ ≠ s := by rw [hn]; exact hrs
  have hw : ContDiffAt ℝ 2 (shellProfile s θ) ‖r • θ.1‖ := by
    rw [hn]
    exact shellProfile_contDiffAt hN hs hr hrs θ
  have heq : (fun x : Space N => kernelShell N x s) = fun x => shellProfile s θ ‖x‖ :=
    funext (kernelShell_eq_shellProfile hN s θ)
  have h := (kernelShell_harmonicAt hN hs hxsh).2.eq_of_nhds
  rw [heq, radial_laplacian hx hw, hn] at h
  exact h

end TfcTf000.NewtonRadialHarmonic
end

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology

namespace TfcTf000.NewtonShellInterior

open TfcTf000.NewtonRepresentation TfcTf000.NewtonShellHarmonic TfcTf000.NewtonRadialHarmonic

private theorem flux_hasDerivAt_zero {n : ℕ} (hn : 0 < n) {w : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hw : ContDiffAt ℝ 2 w r)
    (hode : deriv (deriv w) r + (n : ℝ) / r * deriv w r = 0) :
    HasDerivAt (fun t : ℝ => t ^ n * deriv w t) 0 r := by
  have hwd : ContDiffAt ℝ 1 (deriv w) r := hw.derivWithin (by norm_num)
  have hp : r ^ n = r ^ (n - 1) * r := by
    calc
      r ^ n = r ^ ((n - 1) + 1) := by congr 1; omega
      _ = r ^ (n - 1) * r := pow_succ r (n - 1)
  have hode' : r * deriv (deriv w) r + (n : ℝ) * deriv w r = 0 := by
    calc
      _ = r * (deriv (deriv w) r + (n : ℝ) / r * deriv w r) := by
        field_simp [hr.ne'] <;> ring
      _ = 0 := by rw [hode, mul_zero]
  apply ((hasDerivAt_pow n r).mul (hwd.differentiableAt one_ne_zero).hasDerivAt).congr_deriv
  calc
    _ = r ^ (n - 1) * (r * deriv (deriv w) r + (n : ℝ) * deriv w r) := by
      rw [hp]
      ring
    _ = 0 := by rw [hode', mul_zero]

private theorem constant_of_radialODE {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {w : ℝ → ℝ} (hw0 : ContDiffAt ℝ 2 w 0)
    (hw : ∀ r ∈ Ioo (0 : ℝ) s, ContDiffAt ℝ 2 w r)
    (hode : ∀ r ∈ Ioo (0 : ℝ) s,
      deriv (deriv w) r + (n : ℝ) / r * deriv w r = 0) :
    ∀ r ∈ Ioo (0 : ℝ) s, w r = w 0 := by
  let flux : ℝ → ℝ := fun r => r ^ n * deriv w r
  have hflux : ∀ r ∈ Ioo (0 : ℝ) s, HasDerivAt flux 0 r :=
    fun r hr => flux_hasDerivAt_zero hn hr.1 (hw r hr) (hode r hr)
  have hfDiff : DifferentiableOn ℝ flux (Ioo (0 : ℝ) s) :=
    fun r hr => (hflux r hr).differentiableAt.differentiableWithinAt
  have hfZero : (Ioo (0 : ℝ) s).EqOn (deriv flux) 0 :=
    fun r hr => (hflux r hr).deriv
  obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) s).isPreconnected hfDiff hfZero
  have hp0 : Tendsto (fun r : ℝ => r ^ n) (𝓝[>] 0) (𝓝 0) := by
    have hp : Continuous (fun r : ℝ => r ^ n) := by fun_prop
    simpa only [zero_pow hn.ne'] using
      (hp.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hwd0 : ContDiffAt ℝ 1 (deriv w) 0 := hw0.derivWithin (by norm_num)
  have hd0 : Tendsto (deriv w) (𝓝[>] 0) (𝓝 (deriv w 0)) :=
    hwd0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hflux0 : Tendsto flux (𝓝[>] 0) (𝓝 0) := by
    simpa only [flux, zero_mul] using hp0.mul hd0
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < s :=
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds hs)
  have hfluxA : flux =ᶠ[𝓝[>] 0] (fun _ => A) := by
    filter_upwards [hpos, hlt] with r hr hrs
    exact hA r ⟨hr, hrs⟩
  have hA0 : A = 0 := tendsto_nhds_unique
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => A) (𝓝[>] 0) (𝓝 A)).congr' hfluxA.symm) hflux0
  have hwZero : (Ioo (0 : ℝ) s).EqOn (deriv w) 0 := by
    intro r hr
    have h : r ^ n * deriv w r = 0 := (hA r hr).trans hA0
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n hr.1.ne')
  have hwDiff : DifferentiableOn ℝ w (Ioo (0 : ℝ) s) :=
    fun r hr => ((hw r hr).differentiableAt two_ne_zero).differentiableWithinAt
  obtain ⟨B, hB⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) s).isPreconnected hwDiff hwZero
  have hwB : w =ᶠ[𝓝[>] 0] (fun _ => B) := by
    filter_upwards [hpos, hlt] with r hr hrs
    exact hB r ⟨hr, hrs⟩
  have hB0 : B = w 0 := tendsto_nhds_unique
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => B) (𝓝[>] 0) (𝓝 B)).congr' hwB.symm)
    (hw0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  intro r hr
  exact (hB r hr).trans hB0

theorem shellProfile_contDiffAt_zero {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) (θ : UnitSphere N) : ContDiffAt ℝ 2 (shellProfile s θ) 0 := by
  have hnot : ‖(0 : ℝ) • θ.1‖ ≠ s := by
    simpa only [zero_smul, norm_zero] using hs.ne
  have hspace : ContDiffAt ℝ 2 (fun x : Space N => kernelShell N x s) ((0 : ℝ) • θ.1) :=
    (kernelShell_harmonicAt hN hs hnot).1
  have hline : ContDiffAt ℝ 2 (fun t : ℝ => t • θ.1) 0 := by
    exact (contDiffAt_id : ContDiffAt ℝ 2 (fun t : ℝ => t) 0).smul_const θ.1
  have hcomp := hspace.comp (0 : ℝ) hline
  change ContDiffAt ℝ 2 (shellProfile s θ) 0 at hcomp
  exact hcomp

theorem shellProfile_eq_origin_of_lt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r < s) (θ : UnitSphere N) :
    shellProfile s θ r = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hn : 0 < N - 1 := by omega
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hconst := constant_of_radialODE hn hs (shellProfile_contDiffAt_zero hN hs θ)
    (fun t ht => shellProfile_contDiffAt hN hs ht.1 (ne_of_lt ht.2) θ)
    (fun t ht => by rw [hcast]; exact shellProfile_ode hN hs ht.1 (ne_of_lt ht.2) θ)
    r ⟨hr, hrs⟩
  calc
    shellProfile s θ r = shellProfile s θ 0 := hconst
    _ = kernelShell N 0 s := by simp only [shellProfile, zero_smul]
    _ = _ := kernelShell_origin hN hs

theorem kernelShell_eq_origin_of_norm_lt {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hxs : ‖x‖ < s) :
    kernelShell N x s = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  by_cases hx : x = 0
  · subst x
    exact kernelShell_origin hN hs
  · let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    rw [kernelShell_eq_shellProfile hN s θ x]
    exact shellProfile_eq_origin_of_lt hN hs (norm_pos_iff.mpr hx) hxs θ

end TfcTf000.NewtonShellInterior
end

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.NewtonShellExterior

open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadialHarmonic TfcTf000.NewtonShellInterior

private theorem displacement_norm_swap {N : ℕ} (r s : ℝ) (θ η : UnitSphere N) :
    ‖r • θ.1 - s • η.1‖ = ‖s • θ.1 - r • η.1‖ := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have hη : ‖η.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using η.2
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hθ, hη, one_pow, mul_one, real_inner_smul_left, real_inner_smul_right]
  ring

theorem shellProfile_swap {N : ℕ} (hN : 3 ≤ N) (s r : ℝ) (θ : UnitSphere N) :
    shellProfile s θ r = shellProfile r θ s := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  unfold shellProfile kernelShell
  apply integral_congr_ae
  exact Eventually.of_forall (fun η => by
    change rieszKernel N 2 (r • θ.1 - s • η.1) = rieszKernel N 2 (s • θ.1 - r • η.1)
    simp only [rieszKernel_eq_norm_rpow hNr, displacement_norm_swap r s θ η])

theorem shellProfile_eq_origin_of_gt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hsr : s < r) (θ : UnitSphere N) :
    shellProfile s θ r = r ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  rw [shellProfile_swap hN]
  exact shellProfile_eq_origin_of_lt hN (lt_trans hs hsr) hs hsr θ

theorem kernelShell_eq_origin_of_norm_gt {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hsx : s < ‖x‖) :
    kernelShell N x s = ‖x‖ ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_trans hs hsx)
  let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  rw [kernelShell_eq_shellProfile hN s θ x]
  exact shellProfile_eq_origin_of_gt hN hs hsx θ

theorem kernelShell_eq_max_of_norm_ne {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hxs : ‖x‖ ≠ s) :
    kernelShell N x s = (max ‖x‖ s) ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  rcases lt_or_gt_of_ne hxs with hlt | hgt
  · rw [max_eq_right hlt.le]
    exact kernelShell_eq_origin_of_norm_lt hN hs hlt
  · rw [max_eq_left hgt.le]
    exact kernelShell_eq_origin_of_norm_gt hN hs hgt

end TfcTf000.NewtonShellExterior
end

noncomputable section

open Set MeasureTheory Filter
open scoped Pointwise Topology

namespace TfcTf000.NewtonSphereNull

open TfcTf000.NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

theorem angular_singleton_null {N : ℕ} (hN : 3 ≤ N) (θ : UnitSphere N) :
    angularMeasure N {θ} = 0 := by
  have hθnorm : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have hθne : θ.1 ≠ 0 := norm_pos_iff.mp (by rw [hθnorm]; norm_num)
  have hline : (ℝ ∙ θ.1 : Submodule ℝ (Space N)) ≠ ⊤ := by
    intro heq
    have hd := congrArg (fun V : Submodule ℝ (Space N) => Module.finrank ℝ V) heq
    rw [finrank_span_singleton hθne, finrank_top] at hd
    have hdim : 1 = N := by
      simpa only [Space, finrank_euclideanSpace, Fintype.card_fin] using hd
    omega
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' ({θ} : Set (UnitSphere N))) ⊆
      (ℝ ∙ θ.1 : Submodule ℝ (Space N)) := by
    intro x hx
    obtain ⟨r, hr, y, hy, hxy⟩ := Set.mem_smul.mp hx
    obtain ⟨η, hη, rfl⟩ := hy
    have hηθ : η = θ := Set.mem_singleton_iff.mp hη
    subst η
    rw [← hxy]
    exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self θ.1)
  have hcNull : lebesgue N (Ioo (0 : ℝ) 1 • (Subtype.val '' ({θ} : Set (UnitSphere N)))) = 0 :=
    measure_mono_null hcone (Measure.addHaar_submodule (lebesgue N) (ℝ ∙ θ.1) hline)
  unfold angularMeasure
  rw [Measure.toSphere_apply' _ (measurableSet_singleton θ), hcNull, mul_zero]

theorem angular_ae_ne {N : ℕ} (hN : 3 ≤ N) (θ : UnitSphere N) :
    ∀ᵐ η ∂angularMeasure N, η ≠ θ := by
  simpa only [Set.mem_singleton_iff] using
    (measure_eq_zero_iff_ae_notMem.mp (angular_singleton_null hN θ))

theorem shell_pole_ne_ae {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s)
    (θ : UnitSphere N) :
    ∀ᵐ η ∂angularMeasure N, s • θ.1 - s • η.1 ≠ 0 := by
  filter_upwards [angular_ae_ne hN θ] with η hη
  intro hz
  apply hη
  apply Subtype.ext
  have heq := congrArg (fun x : Space N => s⁻¹ • x) (sub_eq_zero.mp hz)
  have hv : θ.1 = η.1 := by
    simpa only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using heq
  exact hv.symm

end TfcTf000.NewtonSphereNull
end

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ENNReal

namespace TfcTf000.NewtonShellBoundary

open TfcTf000.NewtonRepresentation TfcTf000.NewtonHarmonic TfcTf000.NewtonAngular
open TfcTf000.NewtonRadialHarmonic TfcTf000.NewtonShellInterior TfcTf000.NewtonShellExterior
open TfcTf000.NewtonSphereNull

private def approachRadius (s : ℝ) (n : ℕ) : ℝ := s * (1 - 1 / ((n : ℝ) + 2))

private theorem approachRadius_bounds {s : ℝ} (hs : 0 < s) (n : ℕ) :
    s / 2 ≤ approachRadius s n ∧ approachRadius s n < s := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have hd0 : 0 < (n : ℝ) + 2 := by linarith
  have hq0 : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hd0
  have hql : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hd
  unfold approachRadius
  constructor <;> nlinarith

private theorem approachRadius_tendsto (s : ℝ) :
    Tendsto (approachRadius s) atTop (𝓝 s) := by
  have hq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      ((tendsto_add_atTop_iff_nat 1).2
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  change Tendsto (fun n : ℕ => s * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 s)
  simpa only [sub_zero, mul_one] using
    (tendsto_const_nhds (x := s)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hq)

private theorem kernel_row_measurable (N : ℕ) (x : Space N) (s : ℝ) :
    Measurable (fun η : UnitSphere N => rieszKernel N 2 (x - s • η.1)) := by
  have hd : Measurable (fun η : UnitSphere N => x - s • η.1) :=
    (measurable_const : Measurable (fun _ : UnitSphere N => x)).sub
      (measurable_subtype_coe.const_smul s)
  exact (rieszKernel_measurable N 2).comp hd

private theorem integrable_of_fatou_constant {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {F : ℕ → A → ℝ} {f : A → ℝ} {c : ℝ}
    (hm : AEStronglyMeasurable f μ) (hpos : 0 ≤ᵐ[μ] f)
    (hI : ∀ n, Integrable (F n) μ) (hP : ∀ n, 0 ≤ᵐ[μ] F n)
    (hV : ∀ n, (∫ a, F n a ∂μ) = c)
    (hL : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (𝓝 (f a))) :
    Integrable f μ := by
  have hlim : (fun a => liminf (fun n => ENNReal.ofReal (F n a)) atTop) =ᵐ[μ]
      fun a => ENNReal.ofReal (f a) := by
    filter_upwards [hL] with a ha
    exact ((ENNReal.continuous_ofReal.tendsto (f a)).comp ha).liminf_eq
  have hval : ∀ n, (∫⁻ a, ENNReal.ofReal (F n a) ∂μ) = ENNReal.ofReal c := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hI n) (hP n), hV n]
  have hfatou := lintegral_liminf_le' (μ := μ) (u := (atTop : Filter ℕ))
    (fun n => (hI n).aemeasurable.ennreal_ofReal)
  rw [lintegral_congr_ae hlim] at hfatou
  simp only [hval, liminf_const] at hfatou
  exact (lintegral_ofReal_ne_top_iff_integrable hm hpos).mp
    (hfatou.trans_lt ENNReal.ofReal_lt_top).ne

private theorem shell_limit_ae {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s)
    (θ : UnitSphere N) :
    ∀ᵐ η ∂angularMeasure N,
      Tendsto (fun n => rieszKernel N 2 (approachRadius s n • θ.1 - s • η.1))
        atTop (𝓝 (rieszKernel N 2 (s • θ.1 - s • η.1))) := by
  filter_upwards [shell_pole_ne_ae hN hs θ] with η hη
  have hd : Tendsto (fun n => approachRadius s n • θ.1 - s • η.1) atTop
      (𝓝 (s • θ.1 - s • η.1)) :=
    ((approachRadius_tendsto s).smul_const θ.1).sub tendsto_const_nhds
  exact (rieszKernel_harmonicAt hN hη).1.continuousAt.tendsto.comp hd

theorem shell_integrand_integrable_equalRadius {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) (θ : UnitSphere N) :
    Integrable (fun η : UnitSphere N => rieszKernel N 2 (s • θ.1 - s • η.1))
      (angularMeasure N) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  apply integrable_of_fatou_constant
    (F := fun n η => rieszKernel N 2 (approachRadius s n • θ.1 - s • η.1))
    (c := s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2))
  · exact (kernel_row_measurable N (s • θ.1) s).aestronglyMeasurable
  · exact Eventually.of_forall (fun η => rieszKernel_nonneg (by norm_num) hNr _)
  · intro n
    have hb := approachRadius_bounds hs n
    have hr : 0 < approachRadius s n := lt_of_lt_of_le (half_pos hs) hb.1
    have hx : ‖approachRadius s n • θ.1‖ ≠ s := by
      rw [norm_positive_smul_sphere θ hr]
      exact ne_of_lt hb.2
    exact shell_integrand_integrable hN hs hx
  · intro n
    exact Eventually.of_forall (fun η => rieszKernel_nonneg (by norm_num) hNr _)
  · intro n
    change shellProfile s θ (approachRadius s n) = _
    have hb := approachRadius_bounds hs n
    exact shellProfile_eq_origin_of_lt hN hs
      (lt_of_lt_of_le (half_pos hs) hb.1) hb.2 θ
  · exact shell_limit_ae hN hs θ

private theorem displacement_lower_bound {N : ℕ} {s r : ℝ} (hs : 0 < s)
    (hr : s / 2 ≤ r) (θ η : UnitSphere N) :
    (1 / 2 : ℝ) * ‖s • θ.1 - s • η.1‖ ≤ ‖r • θ.1 - s • η.1‖ := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have hη : ‖η.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using η.2
  have hi : ⟪θ.1, η.1⟫ ≤ (1 : ℝ) := by
    simpa only [hθ, hη, mul_one] using real_inner_le_norm θ.1 η.1
  have hp : 0 ≤ 2 * s * (r - s / 2) * (1 - ⟪θ.1, η.1⟫) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.le) (sub_nonneg.mpr hr))
      (sub_nonneg.mpr hi)
  have hid : ‖r • θ.1 - s • η.1‖ ^ 2 -
      (1 / 2 : ℝ) * ‖s • θ.1 - s • η.1‖ ^ 2 =
      (r - s) ^ 2 + 2 * s * (r - s / 2) * (1 - ⟪θ.1, η.1⟫) := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hθ, hη, one_pow, mul_one, real_inner_smul_left, real_inner_smul_right]
    ring
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)).mp
  nlinarith [sq_nonneg (r - s), sq_nonneg ‖s • θ.1 - s • η.1‖]

private theorem kernel_domination {N : ℕ} (hN : 3 ≤ N) {s r : ℝ} (hs : 0 < s)
    (hr : s / 2 ≤ r) (θ η : UnitSphere N) (hη : η ≠ θ) :
    ‖rieszKernel N 2 (r • θ.1 - s • η.1)‖ ≤
      (1 / 2 : ℝ) ^ (2 - (N : ℝ)) * rieszKernel N 2 (s • θ.1 - s • η.1) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hne : s • θ.1 - s • η.1 ≠ 0 := by
    intro hz
    apply hη
    apply Subtype.ext
    have heq := congrArg (fun x : Space N => s⁻¹ • x) (sub_eq_zero.mp hz)
    have hv : θ.1 = η.1 := by
      simpa only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using heq
    exact hv.symm
  have hbase : 0 < (1 / 2 : ℝ) * ‖s • θ.1 - s • η.1‖ :=
    mul_pos (by norm_num) (norm_pos_iff.mpr hne)
  have hpow := Real.rpow_le_rpow_of_nonpos hbase
    (displacement_lower_bound hs hr θ η) (sub_nonpos.mpr hNr.le)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg _)] at hpow
  have hc : 0 ≤ rieszConstant N 2 := (rieszConstant_pos (by norm_num) hNr).le
  rw [norm_rieszKernel (by norm_num) hNr, rieszKernel_eq_norm_rpow hNr]
  calc
    _ ≤ rieszConstant N 2 * ((1 / 2 : ℝ) ^ (2 - (N : ℝ)) *
        ‖s • θ.1 - s • η.1‖ ^ (2 - (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hpow hc
    _ = _ := by ring

theorem shellProfile_eq_origin_equalRadius {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) (θ : UnitSphere N) :
    shellProfile s θ s = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  let F : ℕ → UnitSphere N → ℝ := fun n η =>
    rieszKernel N 2 (approachRadius s n • θ.1 - s • η.1)
  let f : UnitSphere N → ℝ := fun η => rieszKernel N 2 (s • θ.1 - s • η.1)
  let M : ℝ := (1 / 2 : ℝ) ^ (2 - (N : ℝ))
  have hfm : Integrable f (angularMeasure N) := shell_integrand_integrable_equalRadius hN hs θ
  have hmeas : ∀ n, AEStronglyMeasurable (F n) (angularMeasure N) :=
    fun n => (kernel_row_measurable N (approachRadius s n • θ.1) s).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ η ∂angularMeasure N, ‖F n η‖ ≤ M * f η := by
    intro n
    filter_upwards [angular_ae_ne hN θ] with η hη
    exact kernel_domination hN hs (approachRadius_bounds hs n).1 θ η hη
  have hconv := tendsto_integral_of_dominated_convergence (fun η => M * f η)
    hmeas (hfm.const_mul M) hbound (shell_limit_ae hN hs θ)
  have hvalue : ∀ n, (∫ η, F n η ∂angularMeasure N) =
      s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
    intro n
    change shellProfile s θ (approachRadius s n) = _
    have hb := approachRadius_bounds hs n
    exact shellProfile_eq_origin_of_lt hN hs
      (lt_of_lt_of_le (half_pos hs) hb.1) hb.2 θ
  have hconst : Tendsto (fun n => ∫ η, F n η ∂angularMeasure N) atTop
      (𝓝 (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2))) := by
    simpa only [hvalue] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
        s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2)) atTop
        (𝓝 (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2))))
  exact tendsto_nhds_unique hconv hconst

theorem shell_integrand_integrable_all {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s)
    (x : Space N) :
    Integrable (fun η : UnitSphere N => rieszKernel N 2 (x - s • η.1))
      (angularMeasure N) := by
  by_cases hxsh : ‖x‖ = s
  · have hx : x ≠ 0 := norm_pos_iff.mp (by rw [hxsh]; exact hs)
    let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    have heq : s • θ.1 = x := by
      change s • (‖x‖⁻¹ • x) = x
      rw [hxsh, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [← heq]
    exact shell_integrand_integrable_equalRadius hN hs θ
  · exact shell_integrand_integrable hN hs hxsh

theorem kernelShell_eq_max {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s)
    (x : Space N) :
    kernelShell N x s = (max ‖x‖ s) ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  by_cases hxsh : ‖x‖ = s
  · have hx : x ≠ 0 := norm_pos_iff.mp (by rw [hxsh]; exact hs)
    let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    rw [kernelShell_eq_shellProfile hN s θ x, hxsh, max_self]
    exact shellProfile_eq_origin_equalRadius hN hs θ
  · exact kernelShell_eq_max_of_norm_ne hN hs hxsh

end TfcTf000.NewtonShellBoundary
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonConvolution

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonShellBoundary TfcTf000.SmallSetInteraction

theorem radialDensity_mass_integrable {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N)) :
    IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)) := by
  have hp := polar_average_integrable (by omega : 1 ≤ N) hrho
  have hs : IntegrableOn (fun s => (angularFactor N)⁻¹ * (s ^ (N - 1) *
      ∫ η : UnitSphere N, rho ‖s • η.1‖ ∂angularMeasure N)) (Ioi (0 : ℝ)) :=
    hp.const_mul (angularFactor N)⁻¹
  apply IntegrableOn.congr_fun hs _ measurableSet_Ioi
  intro s hsmem
  have hs0 : 0 < s := mem_Ioi.mp hsmem
  have hn : ∀ η : UnitSphere N, ‖s • η.1‖ = s :=
    fun η => norm_positive_smul_sphere η hs0
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  simp only [hn, integral_const, smul_eq_mul, angularMeasure_mass hN]
  rw [← Real.rpow_natCast, hcast]
  field_simp [(angularFactor_pos hN).ne'] <;> ring

theorem densityPotential_eq_radialPotential {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N))
    {x : Space N} (hx : x ≠ 0)
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    densityPotential N 2 (fun y => rho ‖y‖) x = radialPotential N rho ‖x‖ := by
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let g : ℝ → ℝ := fun s => s ^ (N - 1) * (kernelShell N x s * rho s)
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hrow := TfcTf000.PotentialRegularity.densityPotential_row_integrable
    (by omega : 1 ≤ N) (by norm_num : (0 : ℝ) < 2) hNr hrho hlocal
  have hgp := polar_average_integrable (by omega : 1 ≤ N) hrow
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    apply hgp.congr_fun _ measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hn : ∀ η : UnitSphere N, ‖s • η.1‖ = s :=
      fun η => norm_positive_smul_sphere η hs0
    simp only [hn, integral_mul_const, g, kernelShell]
  have hunion : Ioc (0 : ℝ) r ∪ Ioi r = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨hs, _⟩ | hs)
      · exact hs
      · exact lt_trans hr hs
    · intro hs
      by_cases hsr : s ≤ r
      · exact Or.inl ⟨hs, hsr⟩
      · exact Or.inr (lt_of_not_ge hsr)
  have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
    rw [Set.disjoint_left]
    intro s hs ht
    exact (not_lt_of_ge hs.2) ht
  have hfarSub : Ioi r ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans hr hs
  have hsplit := setIntegral_union hdisj measurableSet_Ioi
    (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set hfarSub)
  rw [hunion] at hsplit
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hnear : (∫ s in Ioc (0 : ℝ) r, g s) =
      (r ^ (2 - (N : ℝ)) * radialMass N rho r) / ((N : ℝ) - 2) := by
    rw [radialMass, intervalIntegral.integral_of_le hr.le, ← integral_const_mul, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only [g]
    rw [kernelShell_eq_max hN hs.1 x, max_eq_left hs.2, ← Real.rpow_natCast, hcast]
    ring
  have hfar : (∫ s in Ioi r, g s) = radialTail rho r / ((N : ℝ) - 2) := by
    rw [radialTail, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := lt_trans hr hs
    dsimp only [g]
    rw [kernelShell_eq_max hN hs0 x, max_eq_right hs.le]
    have he : ((N - 1 : ℕ) : ℝ) + (2 - (N : ℝ)) = 1 := by rw [hcast]; ring
    have hpow : s ^ (N - 1) * s ^ (2 - (N : ℝ)) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs0, he, Real.rpow_one]
    calc
      _ = (s ^ (N - 1) * s ^ (2 - (N : ℝ))) *
          (rho s / ((N : ℝ) - 2)) := by ring
      _ = _ := by rw [hpow]; ring
  rw [densityPotential_eq_polar hN hrho hlocal]
  change (∫ s in Ioi (0 : ℝ), g s) = radialPotential N rho r
  rw [hsplit, hnear, hfar, radialPotential]
  ring

theorem potential_eq_radialPotential_of_ae_radial {params : Parameters} {u : Profile params.N}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) {rho : ℝ → ℝ}
    (hrep : absPow params.p u =ᵐ[lebesgue params.N] fun y => rho ‖y‖)
    (hrho : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N))
    {x : Space params.N} (hx : x ≠ 0)
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    potential params u x = radialPotential params.N rho ‖x‖ := by
  calc
    potential params u x = ∫ s in Ioi (0 : ℝ), s ^ (params.N - 1) *
        (kernelShell params.N x s * rho s) :=
      potential_eq_polar_of_ae_radial hN ha hrep hrho hlocal
    _ = densityPotential params.N 2 (fun y => rho ‖y‖) x :=
      (densityPotential_eq_polar hN hrho hlocal).symm
    _ = _ := densityPotential_eq_radialPotential hN hrho hx hlocal

end TfcTf000.NewtonConvolution
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonOriginal

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonConvolution

private theorem radialDensity_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    absPow params.p u =ᵐ[lebesgue params.N]
        (fun y => |w.radial ‖y‖| ^ params.p) ∧
      Integrable (fun y : Space params.N => |w.radial ‖y‖| ^ params.p) (lebesgue params.N) ∧
      ∀ x : Space params.N, ∃ R > 0, ∃ K ≥ 0,
        ∀ᵐ y ∂lebesgue params.N,
          y ∈ Metric.ball x R → ‖|w.radial ‖y‖| ^ params.p‖ ≤ K := by
  have hrep : absPow params.p u =ᵐ[lebesgue params.N]
      (fun y => |w.radial ‖y‖| ^ params.p) := by
    filter_upwards [w.ae_eq] with y hy
    simp only [absPow, hy]
  refine ⟨hrep, (hu.density_integrable hp).congr hrep, ?_⟩
  intro x
  obtain ⟨R, hR, K, hK, hb⟩ := hu.density_locally_bounded hp x
  refine ⟨R, hR, K, hK, ?_⟩
  filter_upwards [hb, hrep] with y hy hyeq hball
  rw [← hyeq]
  exact hy hball

set_option maxHeartbeats 900000 in

theorem solution_potential_eq_newton {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    {x : Space params.N} (hx : x ≠ 0) :
    potential params u x =
      radialPotential params.N (fun r => |w.radial r| ^ params.p) ‖x‖ := by
  obtain ⟨hrep, hrho, hlocal⟩ := radialDensity_inputs (params := params) (u := u) hu hp w
  exact potential_eq_radialPotential_of_ae_radial (params := params) (u := u) (rho := fun r => |w.radial r| ^ params.p) hN ha hrep hrho hx (hlocal x)

set_option maxHeartbeats 900000 in

theorem solution_potential_origin_eq_newton {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    potential params u 0 =
      (∫ s in Ioi (0 : ℝ), s * (|w.radial s| ^ params.p)) / ((params.N : ℝ) - 2) := by
  obtain ⟨hrep, hrho, hlocal⟩ := radialDensity_inputs (params := params) (u := u) hu hp w
  calc
    potential params u 0 = ∫ s in Ioi (0 : ℝ), s ^ (params.N - 1) *
        (kernelShell params.N 0 s * (|w.radial s| ^ params.p)) :=
      potential_eq_polar_of_ae_radial (params := params) (u := u) (rho := fun r => |w.radial r| ^ params.p) hN ha hrep hrho (hlocal 0)
    _ = TfcTf000.SmallSetInteraction.densityPotential params.N 2
        (fun y => |w.radial ‖y‖| ^ params.p) 0 :=
      (densityPotential_eq_polar (N := params.N) (x := 0) (rho := fun r => |w.radial r| ^ params.p) hN hrho (hlocal 0)).symm
    _ = _ := densityPotential_origin (rho := fun s => |w.radial s| ^ params.p)
      hN hrho (hlocal 0)

theorem ground_potential_eq_newton {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) {x : Space params.N} (hx : x ≠ 0) :
    potential params u x =
      radialPotential params.N (fun r => |w.radial r| ^ params.p) ‖x‖ :=
  solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx

end TfcTf000.NewtonOriginal
end
