import Conjectures.Tfc.Tf026.N07NewtonKernelRepresentation
import Conjectures.Tfc.Tf026.N07NewtonMonotonicity
import Conjectures.Tfc.Tf026.N07NewtonReaction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual integrated radial Jacobi obstructions

F041 / D6. Both signed moments, both differentiated expressions and both
endpoint conditions are paid by original-ground and weighted Jacobi inputs.
The two zero integral constraints are conclusions, never tangent-family or
Nehari/Pohozaev constraint premises. Positivity of a nonzero normalized
Jacobi solution is a separate unpaid D5 obligation.
-/

noncomputable section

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
