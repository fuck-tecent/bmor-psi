import Conjectures.Tfc.Tf000.KernelIntegrability
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The first Newton integral-to-ODE consumer in G1

Claim TFC-F027, a supporting consumer of the existing all-dimensional Newton
proof, not the full TF-002 uniqueness theorem. The Gamma coefficient is exact.
The concrete one-dimensional representation in G1.2 has the stated flux
derivative and interior radial ODE. No initial-value uniqueness or shooting
conclusion is asserted. Equality of this representation with the original
N-dimensional convolution requires the separately proved spherical shell theorem.

Only pointwise density continuity at the interior point is used for the ODE.
No global density continuity, boundary reaction Lipschitz condition, or absence
of a compact-support jump is assumed. The flux function is continuous even
when the density jumps. The original-ground proofs of the stated radial
integrability hypotheses remain source obligations.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.NewtonRadial

/-- The explicit Gamma expression for the angular factor used in G1. A
surface-measure identification is not asserted merely by this definition. -/
def angularFactor (N : ℕ) : ℝ :=
  2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2)

theorem angularFactor_pos {N : ℕ} (hN : 3 ≤ N) : 0 < angularFactor N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (half_pos hNr))

/-- The literal source coefficient at alpha=2, with no arbitrary multiplier. -/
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

/-- The exact one-dimensional Newton representation G1.2. It is not defined
to be the original convolution; the angular/polar bridge remains separate. -/
def radialPotential (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r ^ (2 - (N : ℝ)) * radialMass N rho r + radialTail rho r) / ((N : ℝ) - 2)

def radialSlope (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  -radialMass N rho r * r ^ (1 - (N : ℝ))

private theorem intervalIntegrable_of_positive_tail {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable f volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
    (hf.mono_set Ioc_subset_Ioi_self)

/-- The flux is continuous across a density jump; this does not claim a
second derivative of the potential through that jump. -/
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

/-- Actual differentiation of G1.2, including cancellation of the local
density terms. The derivative is the integrated source mass, not a premise. -/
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

/-- The source's radial ODE G1.3 at an interior density-continuity point.
The density value at a compact-support jump is not used as an interior limit. -/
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
