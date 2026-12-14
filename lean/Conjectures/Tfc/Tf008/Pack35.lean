import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.Tfc.Tf008.Pack07
import Conjectures.Tfc.Tf008.Pack19
import Conjectures.Tfc.Tf008.Pack21
import Conjectures.Tfc.Tf008.Pack24
import Conjectures.Tfc.Tf008.Pack31

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual integrated radial Jacobi obstructions

F041 / D6. Both signed moments, both differentiated expressions and both
endpoint conditions are paid by original-ground and weighted Jacobi inputs.
The two zero integral constraints are conclusions, never tangent-family or
Nehari/Pohozaev constraint premises. Positivity of a nonzero normalized
Jacobi solution is a separate unpaid D5 obligation.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelObstruction

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonDifferentiation TfcTf000.NewtonOriginal
open TfcTf000.NewtonTail TfcTf000.NewtonMonotonicity TfcTf000.NewtonSubcriticalTailInputs
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient
open TfcTf000.NewtonKernelDensity TfcTf000.NewtonKernelRepresentation

/-- Literal source Wronskian, retaining its physical orientation. -/
def jacobiWronskian (n : ℝ) (V D z E : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ (n - 1) * (D r * z r - V r * E r)

/-- Literal source bilinear Pohozaev expression. -/
def jacobiBilinearPohozaev (n : ℝ) (V D F z E : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ n * (D r * E r + F r * z r) +
    (n - 2) / 2 * r ^ (n - 1) * (z r * D r + V r * E r)

/-- The Wronskian identity follows directly from the two actual ODEs. -/
theorem jacobiWronskian_hasDerivAt {n r f a : ℝ} {V D z E : ℝ → ℝ}
    (hr : 0 < r) (hV : HasDerivAt V (D r) r)
    (hD : HasDerivAt D (-(n - 1) / r * D r - f) r)
    (hz : HasDerivAt z (E r) r)
    (hE : HasDerivAt E (-(n - 1) / r * E r - a * z r) r) :
    HasDerivAt (jacobiWronskian n V D z E)
      (r ^ (n - 1) * (V r * a - f) * z r) r := by
  have hp := Real.hasDerivAt_rpow_const (x := r) (p := n - 1) (Or.inl hr.ne')
  have hd := hp.mul ((hD.mul hz).sub (hV.mul hE))
  change HasDerivAt (jacobiWronskian n V D z E) _ r at hd
  apply hd.congr_deriv
  dsimp only [jacobiWronskian, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  have hpow : r ^ ((n - 1) - 1) = r ^ (n - 1) / r := by
    rw [Real.rpow_sub hr, Real.rpow_one]
  rw [hpow]
  field_simp [hr.ne'] <;> ring

/-- The independent bilinear Pohozaev identity uses F'(V)V' from the genuine
fixed source derivative. It does not assume a vanishing integrated moment. -/
theorem jacobiBilinearPohozaev_hasDerivAt {n r a : ℝ} {V D F z E : ℝ → ℝ}
    (hr : 0 < r) (hV : HasDerivAt V (D r) r)
    (hD : HasDerivAt D (-(n - 1) / r * D r - F r) r)
    (hF : HasDerivAt F (a * D r) r)
    (hz : HasDerivAt z (E r) r)
    (hE : HasDerivAt E (-(n - 1) / r * E r - a * z r) r) :
    HasDerivAt (jacobiBilinearPohozaev n V D F z E)
      (r ^ (n - 1) * ((n - (n - 2) / 2) * F r -
        (n - 2) / 2 * V r * a) * z r) r := by
  have hp := Real.hasDerivAt_rpow_const (x := r) (p := n) (Or.inl hr.ne')
  have hp1 := Real.hasDerivAt_rpow_const (x := r) (p := n - 1) (Or.inl hr.ne')
  have hd := (hp.mul ((hD.mul hE).add (hF.mul hz))).add
    ((hp1.const_mul ((n - 2) / 2)).mul ((hz.mul hD).add (hV.mul hE)))
  change HasDerivAt (jacobiBilinearPohozaev n V D F z E) _ r at hd
  apply hd.congr_deriv
  dsimp only [jacobiBilinearPohozaev, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  have hpow : r ^ n = r ^ (n - 1) * r := by
    calc
      _ = r ^ ((n - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hr, Real.rpow_one]
  have hpow1 : r ^ ((n - 1) - 1) = r ^ (n - 1) / r := by
    rw [Real.rpow_sub hr, Real.rpow_one]
  rw [hpow, hpow1]
  field_simp [hr.ne'] <;> ring

/-- The first literal moment density in D6. -/
def jacobiXIntegrand (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta r) * z r

/-- The second literal moment density in D6. -/
def jacobiUIntegrand (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ ((params.N : ℝ) - 1) * rayPotential params u theta r *
    radialJacobiCoefficient params u theta r * z r

/-- Both actual moments are absolutely convergent. Original radial mass,
the actual potential's center bound, and the finite variation weight pay this. -/
theorem ground_jacobi_moment_integrability {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z) :
    IntegrableOn (jacobiXIntegrand params u theta z) (Ioi (0 : ℝ)) ∧
      IntegrableOn (jacobiUIntegrand params u theta z) (Ioi (0 : ℝ)) := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  obtain ⟨C, hC, hb⟩ := hz.bounded
  have hzbound : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ‖z r‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hpw := Real.one_le_rpow (by linarith : 1 ≤ 1 + r) (by linarith : 0 ≤ (params.N : ℝ) - 2)
    rw [Real.norm_eq_abs]
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hpw (abs_nonneg (z r))).trans (hb r hr.le).1
  have hFm : IntegrableOn (fun r : ℝ => r ^ ((params.N : ℝ) - 1) *
      sourceReaction params (rayPotential params u theta r)) (Ioi (0 : ℝ)) := by
    apply (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w).congr_fun
      ?_ measurableSet_Ioi
    intro r hr
    exact congrArg (fun y : ℝ => r ^ ((params.N : ℝ) - 1) * y)
      (ground_density_eq_reaction hu w theta hr (Or.inl hp2))
  have hXi := hFm.mul_bdd hz.regular.continuous.aestronglyMeasurable.restrict hzbound
  have hZm := (ground_jacobi_moments_integrable hu hN ha w hp2 theta hz).1
  have hray : Continuous (rayPotential params u theta) := by
    have hc : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
    exact (hu.isSolution.potential_continuous hu.isAdmissible).comp hc
  have hVbound : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ‖rayPotential params u theta r‖ ≤ potential params u 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change ‖potential params u (r • theta.1)‖ ≤ potential params u 0
    rw [Real.norm_of_nonneg (hu.isSolution.potential_pos hu.isAdmissible _).le]
    have hle := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
      (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (mem_Ici.mpr hr.le) hr.le
    simpa only [rayPotential, zero_smul] using hle
  have hUi := hZm.bdd_mul hray.aestronglyMeasurable.restrict hVbound
  refine ⟨hXi, hUi.congr (Eventually.of_forall ?_)⟩
  intro r
  dsimp only [signedRadialDensity, jacobiUIntegrand]
  ring

/-- Actual physical Wronskian. -/
def actualJacobiWronskian (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) : ℝ → ℝ :=
  jacobiWronskian (params.N : ℝ) (rayPotential params u theta)
    (deriv (rayPotential params u theta)) z (deriv z)

/-- Actual physical bilinear Pohozaev expression. -/
def actualJacobiBilinearPohozaev (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) : ℝ → ℝ :=
  jacobiBilinearPohozaev (params.N : ℝ) (rayPotential params u theta)
    (deriv (rayPotential params u theta)) (sourceReaction params ∘ rayPotential params u theta)
    z (deriv z)

private theorem actual_differential_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (rayPotential params u theta) (deriv (rayPotential params u theta) r) r ∧
    HasDerivAt (deriv (rayPotential params u theta))
      (-((params.N : ℝ) - 1) / r * deriv (rayPotential params u theta) r -
        sourceReaction params (rayPotential params u theta r)) r ∧
    HasDerivAt (sourceReaction params ∘ rayPotential params u theta)
      (radialJacobiCoefficient params u theta r * deriv (rayPotential params u theta) r) r ∧
    HasDerivAt z (deriv z r) r ∧
    HasDerivAt (deriv z) (-((params.N : ℝ) - 1) / r * deriv z r -
      radialJacobiCoefficient params u theta r * z r) r := by
  have hV := (ground_potential_hasDerivAt hu hN ha w theta hr).differentiableAt.hasDerivAt
  have hD := ground_hasDerivAt_deriv_reaction hu hN ha w theta hr (Or.inl hp2)
  have hsl := ground_potential_above_sourceLevel hu hN ha w theta hr (Or.inl hp2)
  have hF := ((sourceReaction_hasDerivAt hu.isAdmissible hsl).differentiableAt.hasDerivAt).comp r hV
  have hZ := (hz.regular.differentiable (by norm_num) r).hasDerivAt
  have hE := (hz.regular.differentiable_deriv_two r).hasDerivAt
  have hj := hODE r hr
  have he : deriv (deriv z) r = -((params.N : ℝ) - 1) / r * deriv z r -
      radialJacobiCoefficient params u theta r * z r := by
    dsimp only [JacobiEquation] at hODE
    change deriv (deriv z) r + ((params.N : ℝ) - 1) * deriv z r / r +
      radialJacobiCoefficient params u theta r * z r = 0 at hj
    linear_combination hj
  exact ⟨hV, hD, hF, hZ, by rwa [he] at hE⟩

/-- Literal source W'=r^(N-1)(VF'-F)Z on every positive physical radius. -/
theorem ground_actualJacobiWronskian_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (actualJacobiWronskian params u theta z)
      (jacobiUIntegrand params u theta z r - jacobiXIntegrand params u theta z r) r := by
  obtain ⟨hV, hD, hF, hZ, hE⟩ := actual_differential_inputs hu hN ha w hp2 theta hz hODE hr
  apply (jacobiWronskian_hasDerivAt hr hV hD hZ hE).congr_deriv
  dsimp only [jacobiUIntegrand, jacobiXIntegrand]
  ring

/-- Literal source Q' on every positive physical radius. -/
theorem ground_actualJacobiBilinearPohozaev_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (actualJacobiBilinearPohozaev params u theta z)
      (((params.N : ℝ) - ((params.N : ℝ) - 2) / 2) * jacobiXIntegrand params u theta z r -
        ((params.N : ℝ) - 2) / 2 * jacobiUIntegrand params u theta z r) r := by
  obtain ⟨hV, hD, hF, hZ, hE⟩ := actual_differential_inputs hu hN ha w hp2 theta hz hODE hr
  apply (jacobiBilinearPohozaev_hasDerivAt hr hV hD hF hZ hE).congr_deriv
  dsimp only [jacobiUIntegrand, jacobiXIntegrand, Function.comp_apply]
  ring

private theorem mixed_terms_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 1) * deriv (rayPotential params u theta) r * z r)
      atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 1) * rayPotential params u theta r * deriv z r)
      atTop (𝓝 0) := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hVz := ((solution_potential_flux_tendsto hu.isSolution hu.isAdmissible hN ha w theta).neg).mul
    (hz.tendsto_zero (by linarith)).1
  have hZV := ((ground_jacobi_flux_tendsto hu hN ha w hp2 theta hz hODE).neg).mul
    (ground_ray_tendsto_zero hu w theta)
  simp only [mul_zero] at hVz hZV
  refine ⟨hVz.congr' (Eventually.of_forall ?_), hZV.congr' (Eventually.of_forall ?_)⟩
  · intro r
    change -(-r ^ ((params.N : ℝ) - 1) * deriv (rayPotential params u theta) r) * z r =
      r ^ ((params.N : ℝ) - 1) * deriv (rayPotential params u theta) r * z r
    ring
  · intro r
    ring

private theorem center_endpoints {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z) :
    (ContinuousAt (actualJacobiWronskian params u theta z) 0 ∧
      actualJacobiWronskian params u theta z 0 = 0) ∧
    (ContinuousAt (actualJacobiBilinearPohozaev params u theta z) 0 ∧
      actualJacobiBilinearPohozaev params u theta z 0 = 0) := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hcRay : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hV : ContinuousAt (rayPotential params u theta) 0 :=
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hcRay).continuousAt
  have hD : ContinuousAt (deriv (rayPotential params u theta)) 0 :=
    (ground_hasDerivAt_deriv_center_reaction hu hN ha w theta).continuousAt
  have hZ := hz.regular.continuous.continuousAt (x := (0 : ℝ))
  have hE := (hz.regular.continuous_deriv (by norm_num)).continuousAt (x := (0 : ℝ))
  have hsl : sourceLevel params < rayPotential params u theta 0 := by
    simpa only [rayPotential, zero_smul] using ground_center_above_sourceLevel hu hN ha w theta
  have hF := (sourceReaction_hasDerivAt hu.isAdmissible hsl).continuousAt.comp hV
  have hp : ContinuousAt (fun r : ℝ => r ^ (params.N : ℝ)) 0 :=
    continuousAt_id.rpow_const (Or.inr hu.isAdmissible.N_pos_real.le)
  have hp1 : ContinuousAt (fun r : ℝ => r ^ ((params.N : ℝ) - 1)) 0 :=
    continuousAt_id.rpow_const (Or.inr (by linarith))
  refine ⟨⟨hp1.mul ((hD.mul hZ).sub (hV.mul hE)), ?_⟩,
    ⟨(hp.mul ((hD.mul hE).add (hF.mul hZ))).add
      ((hp1.const_mul (((params.N : ℝ) - 2) / 2)).mul ((hZ.mul hD).add (hV.mul hE))), ?_⟩⟩
  · simp only [actualJacobiWronskian, jacobiWronskian,
      Real.zero_rpow (by linarith : (params.N : ℝ) - 1 ≠ 0), zero_mul]
  · simp only [actualJacobiBilinearPohozaev, jacobiBilinearPohozaev,
      Real.zero_rpow hu.isAdmissible.N_pos_real.ne',
      Real.zero_rpow (by linarith : (params.N : ℝ) - 1 ≠ 0), zero_mul, mul_zero, zero_add]

/-- The actual Wronskian endpoint at infinity is paid by both genuine flux
limits and the already proved potential/variation decay. -/
theorem ground_actualJacobiWronskian_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (actualJacobiWronskian params u theta z) atTop (𝓝 0) := by
  obtain ⟨hfirst, hsecond⟩ := mixed_terms_tendsto_zero hu hN ha w hp2 theta hz hODE
  have hd := hfirst.sub hsecond
  simp only [sub_zero] at hd
  apply hd.congr'
  exact Eventually.of_forall (fun r => by
    dsimp only [actualJacobiWronskian, jacobiWronskian]
    ring)

/-- All three terms in the actual bilinear Pohozaev endpoint vanish. This
uses the original strict source decay mk>N+2, not an endpoint assumption. -/
theorem ground_actualJacobiBilinearPohozaev_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (actualJacobiBilinearPohozaev params u theta z) atTop (𝓝 0) := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hg := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  have hneg : Tendsto (fun r : ℝ => r ^ (2 - (params.N : ℝ))) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hn)
  have hkin := (((solution_potential_flux_tendsto hu.isSolution hu.isAdmissible hN ha w theta).neg).mul
    ((ground_jacobi_flux_tendsto hu hN ha w hp2 theta hz hODE).neg)).mul hneg
  simp only [mul_zero] at hkin
  have hkinetic : Tendsto (fun r : ℝ => r ^ (params.N : ℝ) *
      deriv (rayPotential params u theta) r * deriv z r) atTop (𝓝 0) := by
    apply hkin.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hpw : r ^ ((params.N : ℝ) - 1) * r ^ ((params.N : ℝ) - 1) *
        r ^ (2 - (params.N : ℝ)) = r ^ (params.N : ℝ) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      ring
    change (-(-r ^ ((params.N : ℝ) - 1) * deriv (rayPotential params u theta) r) *
      -(-r ^ ((params.N : ℝ) - 1) * deriv z r)) * r ^ (2 - (params.N : ℝ)) = _
    calc
      _ = (r ^ ((params.N : ℝ) - 1) * r ^ ((params.N : ℝ) - 1) *
          r ^ (2 - (params.N : ℝ))) * deriv (rayPotential params u theta) r * deriv z r := by ring
      _ = _ := by rw [hpw]
  have hpower : Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) -
      ((params.N : ℝ) - 2) * sourceDensityExponent params)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (by linarith :
      0 < ((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ))
  have hsrc := ((ground_sourceReaction_scaled_tendsto hu hN ha w hp2 theta).mul hpower).mul
    (hz.tendsto_zero (by linarith)).1
  simp only [mul_zero, zero_mul] at hsrc
  have hsource : Tendsto (fun r : ℝ => r ^ (params.N : ℝ) *
      sourceReaction params (rayPotential params u theta r) * z r) atTop (𝓝 0) := by
    apply hsrc.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hpw : r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params) *
        r ^ ((params.N : ℝ) - ((params.N : ℝ) - 2) * sourceDensityExponent params) =
        r ^ (params.N : ℝ) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    calc
      _ = (r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params) *
          r ^ ((params.N : ℝ) - ((params.N : ℝ) - 2) * sourceDensityExponent params)) *
          sourceReaction params (rayPotential params u theta r) * z r := by ring
      _ = _ := by rw [hpw]
  obtain ⟨hfirst, hsecond⟩ := mixed_terms_tendsto_zero hu hN ha w hp2 theta hz hODE
  have hmixed := (hfirst.add hsecond).const_mul (((params.N : ℝ) - 2) / 2)
  simp only [zero_add, mul_zero] at hmixed
  have hd := (hkinetic.add hsource).add hmixed
  simp only [zero_add] at hd
  apply hd.congr'
  exact Eventually.of_forall (fun r => by
    dsimp only [actualJacobiBilinearPohozaev, jacobiBilinearPohozaev, Function.comp_apply]
    ring)

/-- Both exact D6 signed moments vanish, with no assumed linearized
constraint or neighboring ground-state family. -/
theorem ground_jacobi_integral_obstructions {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    (∫ r in Ioi (0 : ℝ), jacobiXIntegrand params u theta z r) = 0 ∧
      (∫ r in Ioi (0 : ℝ), jacobiUIntegrand params u theta z r) = 0 := by
  obtain ⟨hX, hU⟩ := ground_jacobi_moment_integrability hu hN ha w hp2 theta hz
  obtain ⟨hW0, hQ0⟩ := center_endpoints hu hN ha w hp2 theta hz
  have hIW := integral_Ioi_of_hasDerivAt_of_tendsto hW0.1.continuousWithinAt
    (fun r hr => ground_actualJacobiWronskian_hasDerivAt hu hN ha w hp2 theta hz hODE hr)
    (hU.sub hX) (ground_actualJacobiWronskian_tendsto_zero hu hN ha w hp2 theta hz hODE)
  rw [hW0.2, sub_zero, integral_sub hU hX] at hIW
  have hIQ := integral_Ioi_of_hasDerivAt_of_tendsto hQ0.1.continuousWithinAt
    (fun r hr => ground_actualJacobiBilinearPohozaev_hasDerivAt hu hN ha w hp2 theta hz hODE hr)
    ((hX.const_mul ((params.N : ℝ) - ((params.N : ℝ) - 2) / 2)).sub
      (hU.const_mul (((params.N : ℝ) - 2) / 2)))
    (ground_actualJacobiBilinearPohozaev_tendsto_zero hu hN ha w hp2 theta hz hODE)
  rw [hQ0.2, sub_zero, integral_sub
      (hX.const_mul ((params.N : ℝ) - ((params.N : ℝ) - 2) / 2))
      (hU.const_mul (((params.N : ℝ) - 2) / 2)), integral_const_mul, integral_const_mul] at hIQ
  have heq : (∫ r in Ioi (0 : ℝ), jacobiUIntegrand params u theta z r) =
      (∫ r in Ioi (0 : ℝ), jacobiXIntegrand params u theta z r) := sub_eq_zero.mp hIW
  rw [heq] at hIQ
  constructor
  · linarith
  · rw [heq]
    linarith

end TfcTf000.NewtonKernelObstruction
end S01

section S02
/-!
# Actual signed second Jacobi tails

F041 / D4. The signed density rate is paid by the actual coefficient and
variation leading limits. Both tail integrals are estimated through their
absolute relative errors. The derivative remainder comes from exact signed
flux, never differentiation of an uncontrolled asymptotic remainder.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelSecondTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonTail
open TfcTf000.NewtonSubcriticalTailInputs TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient
open TfcTf000.NewtonKernelDensity TfcTf000.NewtonKernelFlux TfcTf000.NewtonKernelRepresentation

/- The following genuinely signed estimate is copied literally from the
already checked NewtonSecondTail private helper. Its private name cannot
be imported; no new power-tail estimate or nonnegativity input is added. -/
private theorem power_tail_scaled_tendsto {f : ℝ → ℝ} {a b L : ℝ}
    (hab : b + 1 < a)
    (hi : IntegrableOn (fun s : ℝ => s ^ b * f s) (Ioi (0 : ℝ)))
    (hf : Tendsto (fun s : ℝ => s ^ a * f s) atTop (𝓝 L)) :
    Tendsto (fun r : ℝ => r ^ (a - b - 1) * (∫ s in Ioi r, s ^ b * f s))
      atTop (𝓝 (L / (a - b - 1))) := by
  let d : ℝ := a - b - 1
  have hd : 0 < d := by dsimp only [d]; linarith
  have hex : b - a < -1 := by linarith
  apply Metric.tendsto_nhds.2
  intro eps heps
  let delta : ℝ := eps / 2 * d
  have hdelta : 0 < delta := mul_pos (half_pos heps) hd
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.1 hf) delta hdelta)
  filter_upwards [eventually_ge_atTop R0, eventually_gt_atTop (0 : ℝ)] with r hr hr0
  have hIp := integrableOn_Ioi_rpow_of_lt hex hr0
  have hIf : IntegrableOn (fun s : ℝ => s ^ b * f s) (Ioi r) :=
    hi.mono_set (fun s hs => hr0.trans hs)
  have hpow : (∫ s : ℝ in Ioi r, s ^ (b - a)) = r ^ (-d) / d := by
    rw [integral_Ioi_rpow_of_lt hex hr0,
      show b - a + 1 = -d by dsimp only [d]; ring]
    ring
  have hpi : r ^ d * r ^ (-d) = 1 := by
    rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
  have hrow : ∀ s ∈ Ioi r,
      s ^ b * f s - L * s ^ (b - a) = s ^ (b - a) * (s ^ a * f s - L) := by
    intro s hs
    have hs0 := hr0.trans (mem_Ioi.mp hs)
    have hp : s ^ (b - a) * s ^ a = s ^ b := by
      rw [← Real.rpow_add hs0, sub_add_cancel]
    rw [mul_sub, ← mul_assoc, hp]
    ring
  have hJ : (∫ s in Ioi r, s ^ b * f s - L * s ^ (b - a)) =
      (∫ s in Ioi r, s ^ b * f s) - L * (r ^ (-d) / d) := by
    rw [integral_sub hIf (hIp.const_mul _), integral_const_mul, hpow]
  have hnorm : ‖(∫ s in Ioi r, s ^ b * f s - L * s ^ (b - a))‖ ≤ delta * (r ^ (-d) / d) := by
    have hmajor : IntegrableOn (fun s : ℝ => delta * s ^ (b - a)) (Ioi r) := hIp.const_mul delta
    have hbound : ∀ᵐ s : ℝ ∂volume.restrict (Ioi r),
        ‖s ^ b * f s - L * s ^ (b - a)‖ ≤ delta * s ^ (b - a) := by
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      apply Eventually.of_forall
      intro s hs
      have hs0 := hr0.trans (mem_Ioi.mp hs)
      have he : ‖s ^ a * f s - L‖ < delta := by
        simpa only [dist_eq_norm] using hR0 s (hr.trans (mem_Ioi.mp hs).le)
      rw [hrow s hs, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
      calc
        _ ≤ s ^ (b - a) * delta := mul_le_mul_of_nonneg_left he.le (Real.rpow_nonneg hs0.le _)
        _ = _ := by ring
    have h := norm_integral_le_of_norm_le hmajor hbound
    rwa [integral_const_mul, hpow] at h
  have hscaled : r ^ d * (∫ s in Ioi r, s ^ b * f s) - L / d =
      r ^ d * (∫ s in Ioi r, s ^ b * f s - L * s ^ (b - a)) := by
    rw [hJ]
    calc
      _ = r ^ d * (∫ s in Ioi r, s ^ b * f s) - L * (r ^ d * r ^ (-d)) / d := by rw [hpi]; ring
      _ = _ := by ring
  have hfinal : ‖r ^ d * (∫ s in Ioi r, s ^ b * f s) - L / d‖ ≤ eps / 2 := by
    rw [hscaled, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
    calc
      _ ≤ r ^ d * (delta * (r ^ (-d) / d)) :=
        mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hr0.le _)
      _ = delta / d := by
        calc
          _ = delta * (r ^ d * r ^ (-d)) / d := by ring
          _ = _ := by rw [hpi]; ring
      _ = eps / 2 := by dsimp only [delta]; field_simp [hd.ne']
  change dist (r ^ d * (∫ s in Ioi r, s ^ b * f s)) (L / d) < eps
  rw [dist_eq_norm]
  exact hfinal.trans_lt (by linarith)

/-- The literal signed density has the exact D4 leading coefficient. -/
theorem ground_jacobi_density_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params) *
      signedRadialDensity params u theta z r) atTop
      (𝓝 (sourceDensityExponent params * (tailCoefficient params u) ^ (sourceDensityExponent params - 1) *
        variationTailCoefficient params u theta z)) := by
  have hd := (ground_radialJacobiCoefficient_scaled_tendsto hu hN ha w hp2 theta).mul
    (ground_jacobi_scaled_tendsto hu hN ha w hp2 theta hz hODE)
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hp : r ^ (((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) *
      r ^ ((params.N : ℝ) - 2) = r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  dsimp only [signedRadialDensity]
  calc
    _ = (r ^ (((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) *
        r ^ ((params.N : ℝ) - 2)) * radialJacobiCoefficient params u theta r * z r := by ring
    _ = _ := by rw [hp]; ring

/-- The signed remaining mass has the D4 coefficient, with no sign or
prescribed density-tail input. -/
theorem ground_jacobi_remaining_mass_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ)) *
      (∫ s in Ioi r, s ^ ((params.N : ℝ) - 1) * signedRadialDensity params u theta z s)) atTop
      (𝓝 ((sourceDensityExponent params * (tailCoefficient params u) ^ (sourceDensityExponent params - 1) *
        variationTailCoefficient params u theta z) /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ)))) := by
  have hgap := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  have hd := power_tail_scaled_tendsto (by linarith :
      ((params.N : ℝ) - 1) + 1 < ((params.N : ℝ) - 2) * sourceDensityExponent params)
    (ground_jacobi_moments_integrable hu hN ha w hp2 theta hz).1
    (ground_jacobi_density_scaled_tendsto hu hN ha w hp2 theta hz hODE)
  simpa only [show ((params.N : ℝ) - 2) * sourceDensityExponent params - ((params.N : ℝ) - 1) - 1 =
    ((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ) by ring] using hd

/-- The signed first tail integral has the other exact D4 coefficient. -/
theorem ground_jacobi_tailIntegral_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - 2) *
      radialTail (signedRadialDensity params u theta z) r) atTop
      (𝓝 ((sourceDensityExponent params * (tailCoefficient params u) ^ (sourceDensityExponent params - 1) *
        variationTailCoefficient params u theta z) /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) := by
  have hgap := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  have hn := hu.isAdmissible.N_pos_real
  have hi : IntegrableOn (fun s : ℝ => s ^ (1 : ℝ) * signedRadialDensity params u theta z s)
      (Ioi (0 : ℝ)) := by
    simpa only [Real.rpow_one] using (ground_jacobi_moments_integrable hu hN ha w hp2 theta hz).2
  have hd := power_tail_scaled_tendsto (by linarith :
      (1 : ℝ) + 1 < ((params.N : ℝ) - 2) * sourceDensityExponent params) hi
    (ground_jacobi_density_scaled_tendsto hu hN ha w hp2 theta hz hODE)
  simpa only [radialTail, Real.rpow_one, show ((params.N : ℝ) - 2) * sourceDensityExponent params - 1 - 1 =
    ((params.N : ℝ) - 2) * sourceDensityExponent params - 2 by ring] using hd

/-- Literal signed second remainder of Z, paid by exact representation and
both signed tail integrals. It is valid also for a zero leading coefficient. -/
theorem ground_jacobi_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - 2) *
      (variationTailCoefficient params u theta z * r ^ (2 - (params.N : ℝ)) - z r)) atTop
      (𝓝 ((sourceDensityExponent params * (tailCoefficient params u) ^ (sourceDensityExponent params - 1) *
        variationTailCoefficient params u theta z) /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ)) /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) := by
  let n : ℝ := params.N
  let a : ℝ := (n - 2) * sourceDensityExponent params
  let L : ℝ := sourceDensityExponent params * (tailCoefficient params u) ^ (sourceDensityExponent params - 1) *
    variationTailCoefficient params u theta z
  let rho := signedRadialDensity params u theta z
  have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < params.N)
  have hna : n < a := by
    have hg := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
    change n + 2 < a at hg
    linarith
  have hd := ((ground_jacobi_remaining_mass_scaled_tendsto hu hN ha w hp2 theta hz hODE).sub
    (ground_jacobi_tailIntegral_scaled_tendsto hu hN ha w hp2 theta hz hODE)).div_const (n - 2)
  have hc : (L / (a - n) - L / (a - 2)) / (n - 2) = L / (a - n) / (a - 2) := by
    field_simp [(sub_pos.mpr hn).ne', (sub_pos.mpr hna).ne', (sub_pos.mpr (hn.trans hna)).ne'] <;> ring
  change Tendsto _ atTop (𝓝 ((L / (a - n) - L / (a - 2)) / (n - 2))) at hd
  rw [hc] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hm := (ground_jacobi_moments_integrable hu hN ha w hp2 theta hz).1
  have hmass : (∫ s in Ioi (0 : ℝ), s ^ (n - 1) * rho s) -
      (∫ s in Ioi r, s ^ (n - 1) * rho s) = radialMass params.N rho r :=
    intervalIntegral.integral_Ioi_sub_Ioi hm hr.le
  have hzrep := ground_jacobi_eq_radialPotential hu hN ha w hp2 theta hz hODE r hr
  have hpow : r ^ (a - 2) * r ^ (2 - n) = r ^ (a - n) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  change (r ^ (a - n) * (∫ s in Ioi r, s ^ (n - 1) * rho s) -
      r ^ (a - 2) * radialTail rho r) / (n - 2) =
    r ^ (a - 2) * (variationTailCoefficient params u theta z * r ^ (2 - n) - z r)
  rw [hzrep, radialPotential, variationTailCoefficient, ← hmass]
  calc
    _ = r ^ (a - 2) * ((r ^ (2 - n) * (∫ s in Ioi r, s ^ (n - 1) * rho s) -
        radialTail rho r) / (n - 2)) := by
      calc
        _ = ((r ^ (a - 2) * r ^ (2 - n)) * (∫ s in Ioi r, s ^ (n - 1) * rho s) -
          r ^ (a - 2) * radialTail rho r) / (n - 2) := by rw [hpow]
        _ = _ := by ring
    _ = _ := by ring

/-- The exact cancellation r Z'+m Z equals the actual signed first tail.
This is an identity of the physical equation, not an asymptotic derivative. -/
theorem ground_jacobi_flux_combination_eq_tail {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {r : ℝ} (hr : 0 < r) :
    r * deriv z r + ((params.N : ℝ) - 2) * z r = radialTail (signedRadialDensity params u theta z) r := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hpow : r * r ^ (1 - (params.N : ℝ)) = r ^ (2 - (params.N : ℝ)) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (1 - (params.N : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring
  rw [jacobi_deriv_eq_radialSlope hN hz.regular hODE
    (radialJacobiCoefficient_continuous hu hp2 theta).continuousOn hr,
    ground_jacobi_eq_radialPotential hu hN ha w hp2 theta hz hODE r hr, radialSlope, radialPotential]
  change r * (-radialMass params.N (signedRadialDensity params u theta z) r * r ^ (1 - (params.N : ℝ))) +
    ((params.N : ℝ) - 2) * ((r ^ (2 - (params.N : ℝ)) * radialMass params.N
      (signedRadialDensity params u theta z) r + radialTail (signedRadialDensity params u theta z) r) /
      ((params.N : ℝ) - 2)) = _
  calc
    _ = -(r * r ^ (1 - (params.N : ℝ))) * radialMass params.N (signedRadialDensity params u theta z) r +
      (r ^ (2 - (params.N : ℝ)) * radialMass params.N (signedRadialDensity params u theta z) r +
        radialTail (signedRadialDensity params u theta z) r) := by field_simp [(sub_pos.mpr hn).ne'] <;> ring
    _ = _ := by rw [hpow]; ring

/-- The signed second derivative-tail combination is paid by integrated
flux; no o-term differentiation is involved. -/
theorem ground_jacobi_flux_combination_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - 2) *
      (r * deriv z r + ((params.N : ℝ) - 2) * z r)) atTop
      (𝓝 ((sourceDensityExponent params * (tailCoefficient params u) ^ (sourceDensityExponent params - 1) *
        variationTailCoefficient params u theta z) /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) := by
  apply (ground_jacobi_tailIntegral_scaled_tendsto hu hN ha w hp2 theta hz hODE).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [ground_jacobi_flux_combination_eq_tail hu hN ha w hp2 theta hz hODE hr]

end TfcTf000.NewtonKernelSecondTail
end S02

section S03
/-!
# Original Jacobi zero-tail contraction

F041 / D1. The signed representation is already a derived theorem. Zero
signed coefficient gives its actual Volterra tail identity. The original
weighted supremum contracts by the exact two-power Newton integral, using
the actual coefficient decay. Physical Cauchy uniqueness then extends the
zero tail through all nonnegative radii. No variation sign is assumed.

The two private Newton power-kernel proofs are literal source reuse from
frozen NewtonTailUniqueness, with no alteration to the accepted project.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelZeroTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonSourceAsymptotics
open TfcTf000.NewtonSubcriticalTailInputs TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelDensity TfcTf000.NewtonKernelRepresentation TfcTf000.NewtonKernelIVP

private theorem tail_kernel_nonneg {n r s : ℝ} (hn : 2 < n)
    (hr : 0 < r) (hrs : r ≤ s) :
    0 ≤ r ^ (2 - n) * s ^ (n - 1) - s := by
  have hs : 0 < s := hr.trans_le hrs
  have hpow := Real.rpow_le_rpow hr.le hrs (sub_pos.mpr hn).le
  have hpi : r ^ (2 - n) * r ^ (n - 2) = 1 := by
    rw [← Real.rpow_add hr, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
  have hrat : 1 ≤ r ^ (2 - n) * s ^ (n - 2) := by
    rw [← hpi]
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le _)
  have hsrow : s ^ (n - 1) = s ^ (n - 2) * s := by
    calc
      _ = s ^ ((n - 2) + 1) := by congr 1; ring
      _ = s ^ (n - 2) * s ^ (1 : ℝ) := Real.rpow_add hs _ _
      _ = _ := by rw [Real.rpow_one]
  rw [hsrow]
  nlinarith

/-- Exact integration of the same nonnegative power kernel as G4.1.
This is proved from the two ordinary convergent improper power integrals. -/
private theorem tail_kernel_power {n a r : ℝ} (hn : 2 < n)
    (ha : n < a) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) (Ioi r) ∧
      r ^ (n - 2) / (n - 2) *
        (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) =
          r ^ (n - a) / ((a - n) * (a - 2)) := by
  have hna : n - 1 - a < -1 := by linarith
  have h2a : 1 - a < -1 := by linarith
  have hI1 := integrableOn_Ioi_rpow_of_lt hna hr
  have hI2 := integrableOn_Ioi_rpow_of_lt h2a hr
  have heq : EqOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))
      (fun s : ℝ => r ^ (2 - n) * s ^ (n - 1 - a) - s ^ (1 - a)) (Ioi r) := by
    intro s hs
    have hs0 := hr.trans (mem_Ioi.mp hs)
    calc
      _ = r ^ (2 - n) * (s ^ (n - 1) * s ^ (-a)) - s ^ (1 : ℝ) * s ^ (-a) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hs0, ← Real.rpow_add hs0,
          show n - 1 + -a = n - 1 - a by ring, show (1 : ℝ) + -a = 1 - a by ring]
  have hI : IntegrableOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) (Ioi r) :=
    IntegrableOn.congr_fun ((hI1.const_mul (r ^ (2 - n))).sub hI2) heq.symm measurableSet_Ioi
  refine ⟨hI, ?_⟩
  have hInt : (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) =
      r ^ (2 - n) * (-r ^ (n - a) / (n - a)) - (-r ^ (2 - a) / (2 - a)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => heq hs),
      integral_sub (hI1.const_mul _) hI2, integral_const_mul,
      integral_Ioi_rpow_of_lt hna hr, integral_Ioi_rpow_of_lt h2a hr,
      show n - 1 - a + 1 = n - a by ring, show (1 : ℝ) - a + 1 = 2 - a by ring]
  have hpi : r ^ (n - 2) * r ^ (2 - n) = 1 := by
    rw [← Real.rpow_add hr, show n - 2 + (2 - n) = 0 by ring, Real.rpow_zero]
  have hpa : r ^ (n - 2) * r ^ (2 - a) = r ^ (n - a) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [hInt]
  calc
    _ = (-(r ^ (n - 2) * r ^ (2 - n)) * r ^ (n - a) / (n - a) +
        (r ^ (n - 2) * r ^ (2 - a)) / (2 - a)) / (n - 2) := by ring
    _ = (-r ^ (n - a) / (n - a) + r ^ (n - a) / (2 - a)) / (n - 2) := by
      rw [hpi, hpa]
      ring
    _ = _ := by
      field_simp [(sub_pos.mpr hn).ne', (sub_pos.mpr ha).ne',
        (sub_neg.mpr ha).ne, (sub_neg.mpr (hn.trans ha)).ne,
        (sub_pos.mpr (hn.trans ha)).ne'] <;> ring

/-- The signed zero-mass Newton potential has exactly the source's
Volterra kernel; absolute convergence follows from the paid scalar moments. -/
theorem radialPotential_zeroMass_volterra {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hzero : (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) = 0)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (r ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) - s) * rho s) (Ioi r) ∧
      radialPotential N rho r =
        -(∫ s in Ioi r, (r ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) - s) * rho s) / ((N : ℝ) - 2) := by
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := fun _ hs => hr.trans hs
  have hM := hmass.mono_set hsub
  have hT := htail.mono_set hsub
  have hK : IntegrableOn (fun s : ℝ => (r ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) - s) * rho s) (Ioi r) :=
    IntegrableOn.congr_fun ((hM.const_mul (r ^ (2 - (N : ℝ)))).sub hT)
      (fun _ _ => by dsimp; ring) measurableSet_Ioi
  refine ⟨hK, ?_⟩
  have hrest : (∫ s in Ioi r, s ^ ((N : ℝ) - 1) * rho s) = -radialMass N rho r := by
    have h := setIntegral_sdiff measurableSet_Ioc hmass
      (show Ioc (0 : ℝ) r ⊆ Ioi (0 : ℝ) from fun _ hs => hs.1)
    rw [Ioi_sdiff_Ioc, max_eq_right hr.le, hzero] at h
    simpa only [radialMass, intervalIntegral.integral_of_le hr.le, zero_sub] using h
  have hkernel : (∫ s in Ioi r, (r ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) - s) * rho s) =
      -(r ^ (2 - (N : ℝ)) * radialMass N rho r) - radialTail rho r := by
    calc
      _ = ∫ s in Ioi r, r ^ (2 - (N : ℝ)) * (s ^ ((N : ℝ) - 1) * rho s) - s * rho s := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        ring
      _ = r ^ (2 - (N : ℝ)) * (∫ s in Ioi r, s ^ ((N : ℝ) - 1) * rho s) - radialTail rho r := by
        rw [integral_sub (hM.const_mul _) hT, integral_const_mul]
        rfl
      _ = _ := by rw [hrest]; ring
  rw [hkernel, radialPotential]
  ring

/-- Actual weighted-supremum contraction for the linear physical equation.
The signed total-mass condition is precisely the zero-tail case, rather than
an extra condition in the final kernel theorem. -/
theorem jacobi_eqOn_zero_tail_of_zeroMass {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (hz : WeightedC2Variation ((N : ℝ) - 2) z)
    (hrep : ∀ r > 0, z r = radialPotential N (fun s => a s * z s) r)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * (a s * z s)) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * (a s * z s)) (Ioi (0 : ℝ)))
    (hzero : (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * (a s * z s)) = 0)
    {gamma : ℝ} (hgamma : (N : ℝ) < gamma)
    (hcoeff : ∃ C R0 : ℝ, 0 < C ∧ 0 < R0 ∧ ∀ r ≥ R0,
      ‖a r‖ ≤ C * r ^ (-gamma + ((N : ℝ) - 2))) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, z r = 0 := by
  let n : ℝ := N
  have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < N)
  have hng : n < gamma := hgamma
  have hden : 0 < (gamma - n) * (gamma - 2) :=
    mul_pos (sub_pos.mpr hng) (sub_pos.mpr (hn.trans hng))
  obtain ⟨C, R0, hC, hR0, hb⟩ := hcoeff
  have ht : Tendsto (fun r : ℝ => C * r ^ (n - gamma) / ((gamma - n) * (gamma - 2)))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hng)).const_mul C |>.div_const ((gamma - n) * (gamma - 2))
    simpa only [neg_sub, mul_zero, zero_div] using h
  have he : ∀ᶠ r : ℝ in atTop, R0 ≤ r ∧ C * r ^ (n - gamma) / ((gamma - n) * (gamma - 2)) < 1 := by
    filter_upwards [eventually_ge_atTop R0, ht.eventually (eventually_lt_nhds zero_lt_one)] with r hR hc
    exact ⟨hR, hc⟩
  obtain ⟨R, hRR, hcon⟩ := he.exists
  have hR : 0 < R := hR0.trans_le hRR
  let S : Set ℝ := (fun r : ℝ => r ^ (n - 2) * ‖z r‖) '' Ici R
  have hS : S.Nonempty := ⟨_, ⟨R, mem_Ici.mpr le_rfl, rfl⟩⟩
  obtain ⟨Cz, hCz, hzb⟩ := hz.bounded
  have hSb : BddAbove S := by
    refine ⟨Cz, ?_⟩
    rintro v ⟨r, hr, rfl⟩
    have hr0 : 0 < r := hR.trans_le hr
    have hpw : r ^ (n - 2) ≤ (1 + r) ^ (n - 2) :=
      Real.rpow_le_rpow hr0.le (by linarith) (sub_pos.mpr hn).le
    exact (mul_le_mul_of_nonneg_right hpw (norm_nonneg _)).trans
      (by simpa only [Real.norm_eq_abs] using (hzb r hr0.le).1)
  let M : ℝ := sSup S
  have hMb : ∀ r ≥ R, r ^ (n - 2) * ‖z r‖ ≤ M :=
    fun r hr => le_csSup hSb ⟨r, hr, rfl⟩
  have hM : 0 ≤ M := (mul_nonneg (Real.rpow_nonneg hR.le _) (norm_nonneg _)).trans (hMb R le_rfl)
  have hSource : ∀ s ≥ R, ‖a s * z s‖ ≤ C * M * s ^ (-gamma) := by
    intro s hs
    have hs0 := hR.trans_le hs
    have hpi : s ^ (2 - n) * s ^ (n - 2) = 1 := by
      rw [← Real.rpow_add hs0, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
    have hD := mul_le_mul_of_nonneg_left (hMb s hs) (Real.rpow_nonneg hs0.le (2 - n))
    rw [← mul_assoc, hpi, one_mul] at hD
    have hzBound : ‖z s‖ ≤ M * s ^ (2 - n) := by simpa only [mul_comm] using hD
    calc
      _ = ‖a s‖ * ‖z s‖ := norm_mul _ _
      _ ≤ (C * s ^ (-gamma + (n - 2))) * (M * s ^ (2 - n)) :=
        mul_le_mul (hb s (hRR.trans hs)) hzBound (norm_nonneg _)
          (mul_nonneg hC.le (Real.rpow_nonneg hs0.le _))
      _ = C * M * s ^ (-gamma) := by
        have hpowers : s ^ (-gamma + (n - 2)) * s ^ (2 - n) = s ^ (-gamma) := by
          rw [← Real.rpow_add hs0]
          congr 1
          ring
        calc
          _ = C * M * (s ^ (-gamma + (n - 2)) * s ^ (2 - n)) := by ring
          _ = _ := by rw [hpowers]
  have hcontract : ∀ r ≥ R, r ^ (n - 2) * ‖z r‖ ≤
      (C * R ^ (n - gamma) / ((gamma - n) * (gamma - 2))) * M := by
    intro r hr
    have hr0 := hR.trans_le hr
    have hVolterra := radialPotential_zeroMass_volterra hmass htail hzero hr0
    have hpower := tail_kernel_power hn hng hr0
    have hzEq : z r = -(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * (a s * z s)) / (n - 2) :=
      (hrep r hr0).trans hVolterra.2
    have hmajor : IntegrableOn (fun s : ℝ => C * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-gamma))) (Ioi r) :=
      hpower.1.const_mul (C * M)
    have hJ : ‖(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * (a s * z s))‖ ≤
        ∫ s in Ioi r, C * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-gamma)) := by
      apply norm_integral_le_of_norm_le hmajor
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      apply Eventually.of_forall
      intro s hs
      have hsr := mem_Ioi.mp hs
      have hker := tail_kernel_nonneg hn hr0 hsr.le
      calc
        _ = (r ^ (2 - n) * s ^ (n - 1) - s) * ‖a s * z s‖ := by
          rw [norm_mul, Real.norm_of_nonneg hker]
        _ ≤ (r ^ (2 - n) * s ^ (n - 1) - s) * (C * M * s ^ (-gamma)) :=
          mul_le_mul_of_nonneg_left (hSource s (hr.trans hsr.le)) hker
        _ = _ := by ring
    have hpowR : r ^ (n - gamma) ≤ R ^ (n - gamma) :=
      Real.rpow_le_rpow_of_nonpos hR hr (sub_neg.mpr hng).le
    calc
      _ = (r ^ (n - 2) / (n - 2)) * ‖(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * (a s * z s))‖ := by
        rw [hzEq, norm_div, norm_neg, Real.norm_of_nonneg (sub_pos.mpr hn).le]
        ring
      _ ≤ (r ^ (n - 2) / (n - 2)) * (∫ s in Ioi r, C * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-gamma))) :=
        mul_le_mul_of_nonneg_left hJ (div_nonneg (Real.rpow_nonneg hr0.le _) (sub_pos.mpr hn).le)
      _ = C * M * ((r ^ (n - 2) / (n - 2)) * (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-gamma))) := by
        rw [integral_const_mul]
        ring
      _ = C * M * (r ^ (n - gamma) / ((gamma - n) * (gamma - 2))) := by rw [hpower.2]
      _ ≤ C * M * (R ^ (n - gamma) / ((gamma - n) * (gamma - 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpowR hden.le) (mul_nonneg hC.le hM)
      _ = _ := by ring
  have hMc : M ≤ (C * R ^ (n - gamma) / ((gamma - n) * (gamma - 2))) * M := by
    apply csSup_le hS
    rintro v ⟨r, hr, rfl⟩
    exact hcontract r hr
  have hMz : M = 0 := by nlinarith
  refine ⟨R, hR, ?_⟩
  intro r hr
  have hp := Real.rpow_pos_of_pos (hR.trans_le hr) (n - 2)
  have hnorm : ‖z r‖ = 0 := by
    have h := hMb r hr
    rw [hMz] at h
    nlinarith [norm_nonneg (z r)]
  exact norm_eq_zero.mp hnorm

/-- The original D1 zero-coefficient implication, with every representation,
moment and coefficient-rate input paid from the actual ground and variation. -/
theorem ground_jacobi_eq_zero_of_tailCoefficient_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hzero : variationTailCoefficient params u theta z = 0) : ∀ r ≥ 0, z r = 0 := by
  have hn : (3 : ℝ) ≤ params.N := by exact_mod_cast hN
  have hm : (params.N : ℝ) - 2 ≠ 0 := by linarith
  have htotal : (∫ r in Ioi (0 : ℝ), r ^ ((params.N : ℝ) - 1) *
      signedRadialDensity params u theta z r) = 0 := by
    exact (div_eq_zero_iff.mp hzero).resolve_right hm
  obtain ⟨hmass, htail⟩ := ground_jacobi_moments_integrable hu hN ha w hp2 theta hz
  have hg : (params.N : ℝ) < ((params.N : ℝ) - 2) * sourceDensityExponent params := by
    have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
    linarith
  obtain ⟨R, hR, hzeroTail⟩ := jacobi_eqOn_zero_tail_of_zeroMass hN hz
    (ground_jacobi_eq_radialPotential hu hN ha w hp2 theta hz hODE) hmass htail htotal hg (by
      obtain ⟨C, R0, hC, hR0, hb⟩ := ground_radialJacobiCoefficient_tail_bound hu hN ha w hp2 theta
      refine ⟨C, R0, hC, hR0, ?_⟩
      intro r hr
      convert hb r hr using 1 <;> congr 1 <;> ring)
  have hevent : z =ᶠ[𝓝 (R + 1)] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds (by linarith : R < R + 1)] with r hr
    exact hzeroTail r (mem_Ioi.mp hr).le
  have hd : deriv z (R + 1) = 0 := by simpa only [deriv_const] using hevent.deriv_eq
  exact jacobi_eq_zero_of_cauchy_zero hN (radialJacobiCoefficient_continuous hu hp2 theta)
    hz.regular hODE (by linarith : 0 < R + 1) (hzeroTail (R + 1) (by linarith)) hd

/-- The derived signed tail coefficient of a nonzero original variation
cannot vanish. No nonzero-coefficient premise is inserted later. -/
theorem ground_jacobi_tailCoefficient_ne_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hnonzero : ∃ r ≥ 0, z r ≠ 0) : variationTailCoefficient params u theta z ≠ 0 := by
  intro hzero
  obtain ⟨r, hr, hzr⟩ := hnonzero
  exact hzr (ground_jacobi_eq_zero_of_tailCoefficient_zero hu hN ha w hp2 theta hz hODE hzero r hr)

end TfcTf000.NewtonKernelZeroTail
end S03
