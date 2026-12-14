import Conjectures.Tfc.Tf010.NewtonComparisonForcing
import Conjectures.Tfc.Tf010.NewtonKernelCenterEndpoint
import Conjectures.Tfc.Tf010.NewtonKernelPohozaev
import Conjectures.Tfc.Tf010.NewtonKernelRepresentation
import Conjectures.Tfc.Tf010.NewtonSubcriticalTailInputs
import Conjectures.Tfc.Tf010.NewtonSubcriticalUniqueness
import Conjectures.Tfc.Tf010.P2NearNewtonLinearization
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual signed second Jacobi tails

F041 / D4. The signed density rate is paid by the actual coefficient and
variation leading limits. Both tail integrals are estimated through their
absolute relative errors. The derivative remainder comes from exact signed
flux, never differentiation of an uncontrolled asymptotic remainder.
-/

noncomputable section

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
end
end


section

/-!
# Actual fixed-level Jacobi tail endpoint

F041 / D4. Every limit below is consumed from the signed Newton flux and
the original base-potential tails. The literal fixed-level T has no K
variation. No derivative of an asymptotic remainder or parameter family
is used, and its tail coefficient is not an input.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelTailEndpoint

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonSourceAsymptotics
open TfcTf000.NewtonTail TfcTf000.NewtonSubcriticalTailInputs TfcTf000.NewtonInverseSecondTail
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelDensity
open TfcTf000.NewtonKernelRepresentation TfcTf000.NewtonKernelSecondTail TfcTf000.NewtonKernelInverse
open TfcTf000.NewtonKernelPohozaev

private theorem inverse_scaled_level_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) * t)
      (𝓝[>] 0) (𝓝 (tailCoefficient params u)) := by
  have hm : (params.N : ℝ) - 2 ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))).ne'
  have h := ground_inverse_radius_power_scaled_tendsto hu hN ha w theta ((params.N : ℝ) - 2)
  simpa only [div_self hm, Real.rpow_one] using h

/-- The actual fixed-level variation divided by its radius has the signed
leading coefficient in D4. This does not assume its eventual sign. -/
theorem ground_inverseVariation_div_radius_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun t : ℝ => inverseVariation params u theta z t / inverseRadius params u theta t)
      (𝓝[>] 0) (𝓝 (variationTailCoefficient params u theta z /
        (((params.N : ℝ) - 2) * tailCoefficient params u))) := by
  let m : ℝ := (params.N : ℝ) - 2
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hden := (inverse_scaled_level_tendsto hu hN ha w theta).mul
    (ground_inverse_rw_div_level_tendsto hu hN ha w theta)
  have hdenlim : tailCoefficient params u * m = m * tailCoefficient params u := by ring
  change Tendsto _ (𝓝[>] 0) (𝓝 (tailCoefficient params u * m)) at hden
  rw [hdenlim] at hden
  have hd := ((ground_jacobi_scaled_tendsto hu hN ha w hp2 theta hz hODE).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)).div hden
      (mul_pos hm hell).ne'
  apply hd.congr'
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have ht0 := mem_Ioi.mp ht
  have hr := ground_inverseRadius_pos hu w theta ht0 htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht0 htA
  change ((inverseRadius params u theta t) ^ m * z (inverseRadius params u theta t)) /
      (((inverseRadius params u theta t) ^ m * t) *
        (inverseRadius params u theta t * inverseSpeed params u theta t / t)) =
    (z (inverseRadius params u theta t) / inverseSpeed params u theta t) /
      inverseRadius params u theta t
  field_simp [ht0.ne', hr.ne', hw.ne', (Real.rpow_pos_of_pos hr m).ne'] <;> ring

/-- Literal fixed-level variation of r*w from the physical Jacobi state. -/
def inverseVariationFlux (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  -((params.N : ℝ) - 2) * z (inverseRadius params u theta t) -
    inverseRadius params u theta t * deriv z (inverseRadius params u theta t) +
    inverseRadius params u theta t * sourceReaction params t *
      z (inverseRadius params u theta t) / inverseSpeed params u theta t

/-- The exact signed flux pays the first D4 fixed-level second-tail
coefficient. No signed density or derivative asymptotic is prescribed. -/
theorem ground_inverseVariationFlux_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun t : ℝ => inverseVariationFlux params u theta z t /
      t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2))) (𝓝[>] 0)
      (𝓝 (-2 * (tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2) - 1) *
        variationTailCoefficient params u theta z /
        (((params.N : ℝ) - 2) * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2)))) := by
  let m : ℝ := (params.N : ℝ) - 2
  let k : ℝ := sourceDensityExponent params
  let e : ℝ := k - 2 / m
  let ell : ℝ := tailCoefficient params u
  let d : ℝ := variationTailCoefficient params u theta z
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hell : 0 < ell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hgap := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  have hn := hu.isAdmissible.N_pos_real
  have ha2 : 0 < m * k - 2 := by
    change (params.N : ℝ) + 2 < m * k at hgap
    linarith
  have hden := (inverse_scaled_level_tendsto hu hN ha w theta).rpow_const
    (p := e) (Or.inl hell.ne')
  have hflux := ((ground_jacobi_flux_combination_scaled_tendsto hu hN ha w hp2 theta hz hODE).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)).div hden
      (Real.rpow_pos_of_pos hell e).ne'
  have hfluxcoeff : (k * ell ^ (k - 1) * d / (m * k - 2)) / ell ^ e =
      k * ell ^ (2 / m - 1) * d / (m * k - 2) := by
    calc
      _ = k * (ell ^ (k - 1) / ell ^ e) * d / (m * k - 2) := by ring
      _ = k * ell ^ ((k - 1) - e) * d / (m * k - 2) := by
        rw [← Real.rpow_sub hell]
      _ = _ := by rw [show (k - 1) - e = 2 / m - 1 by dsimp only [e]; ring]
  change Tendsto _ (𝓝[>] 0) (𝓝 ((k * ell ^ (k - 1) * d / (m * k - 2)) / ell ^ e)) at hflux
  rw [hfluxcoeff] at hflux
  have hcombo : Tendsto (fun t : ℝ =>
      (inverseRadius params u theta t * deriv z (inverseRadius params u theta t) +
        m * z (inverseRadius params u theta t)) / t ^ e) (𝓝[>] 0)
      (𝓝 (k * ell ^ (2 / m - 1) * d / (m * k - 2))) := by
    apply hflux.congr'
    have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
    have ht0 := mem_Ioi.mp ht
    have hr := ground_inverseRadius_pos hu w theta ht0 htA
    have he : m * e = m * k - 2 := by dsimp only [e]; field_simp [hm.ne'] <;> ring
    have hp : ((inverseRadius params u theta t) ^ m * t) ^ e =
        (inverseRadius params u theta t) ^ (m * k - 2) * t ^ e := by
      rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) ht0.le, ← Real.rpow_mul hr.le, he]
    change ((inverseRadius params u theta t) ^ (m * k - 2) *
      (inverseRadius params u theta t * deriv z (inverseRadius params u theta t) +
        m * z (inverseRadius params u theta t))) /
      ((inverseRadius params u theta t) ^ m * t) ^ e = _
    rw [hp]
    field_simp [(Real.rpow_pos_of_pos hr (m * k - 2)).ne',
      (Real.rpow_pos_of_pos ht0 e).ne']
  have hprod := ((sourceReaction_scaled_tendsto_zero hu.isAdmissible hp2).mul
    (ground_inverseVariation_div_radius_tendsto hu hN ha w hp2 theta hz hODE)).mul
      (ground_inverse_radius_power_scaled_tendsto hu hN ha w theta (2 : ℝ))
  have hellpow : ell ^ (2 / m) / ell = ell ^ (2 / m - 1) := by
    simpa only [Real.rpow_one] using (Real.rpow_sub hell (2 / m) 1).symm
  have hprodcoeff : (1 * (d / (m * ell))) * ell ^ (2 / m) =
      ell ^ (2 / m - 1) * d / m := by
    calc
      _ = (ell ^ (2 / m) / ell) * d / m := by ring
      _ = _ := by rw [hellpow]
  change Tendsto _ (𝓝[>] 0) (𝓝 ((1 * (d / (m * ell))) * ell ^ (2 / m))) at hprod
  rw [hprodcoeff] at hprod
  have hterm : Tendsto (fun t : ℝ =>
      (inverseRadius params u theta t * sourceReaction params t * z (inverseRadius params u theta t) /
        inverseSpeed params u theta t) / t ^ e) (𝓝[>] 0)
      (𝓝 (ell ^ (2 / m - 1) * d / m)) := by
    apply hprod.congr'
    have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
    have ht0 := mem_Ioi.mp ht
    have hr := ground_inverseRadius_pos hu w theta ht0 htA
    have hw := ground_inverseSpeed_pos hu hN ha w theta ht0 htA
    have hp : t ^ k = t ^ e * t ^ (2 / m) := by
      rw [← Real.rpow_add ht0]
      congr 1
      dsimp only [e]
      ring
    change ((sourceReaction params t / t ^ k) *
      ((z (inverseRadius params u theta t) / inverseSpeed params u theta t) /
        inverseRadius params u theta t)) *
      ((inverseRadius params u theta t) ^ (2 : ℝ) * t ^ (2 / m)) = _
    rw [hp, Real.rpow_two]
    field_simp [hr.ne', hw.ne', (Real.rpow_pos_of_pos ht0 e).ne',
      (Real.rpow_pos_of_pos ht0 (2 / m)).ne'] <;> ring
  have hd := hterm.sub hcombo
  have hc : ell ^ (2 / m - 1) * d / m -
      k * ell ^ (2 / m - 1) * d / (m * k - 2) =
      -2 * ell ^ (2 / m - 1) * d / (m * (m * k - 2)) := by
    field_simp [hm.ne', ha2.ne'] <;> ring
  rw [hc] at hd
  apply hd.congr'
  apply Eventually.of_forall
  intro t
  dsimp only [inverseVariationFlux, m, Pi.sub_apply]
  ring

private theorem levelJacobiPohozaev_eq_flux {n t : ℝ} {R W F H Z D : ℝ → ℝ}
    (hr : R t ≠ 0) (hw : W t ≠ 0) :
    levelJacobiPohozaev R W H (fun s => Z s / W s) (inverseJacobiSlope n R W F Z D) t =
      (-(n - 2) * Z t - R t * D t + R t * F t * Z t / W t) / 2 +
        (R t * H t / W t) *
          (2 * ((Z t / W t) / R t) -
            (-(n - 2) * Z t - R t * D t + R t * F t * Z t / W t) / (R t * W t)) := by
  dsimp only [levelJacobiPohozaev, inverseJacobiSlope]
  field_simp [hr, hw] <;> ring

/-- The original D4.2 coefficient of literal T is derived from the actual
signed flux and primitive tails, with fixed K identically absent. -/
theorem ground_inverseVariationPohozaev_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun t : ℝ => inverseVariationPohozaev params u theta z t /
      t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2))) (𝓝[>] 0)
      (𝓝 ((2 * (((params.N : ℝ) - 2) / 2 -
          (params.N : ℝ) / (sourceDensityExponent params + 1)) /
        (((params.N : ℝ) - 2) ^ 2 * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) *
        (tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2) - 1) *
        variationTailCoefficient params u theta z)) := by
  let n : ℝ := params.N
  let m : ℝ := n - 2
  let k : ℝ := sourceDensityExponent params
  let e : ℝ := k - 2 / m
  let ell : ℝ := tailCoefficient params u
  let d : ℝ := variationTailCoefficient params u theta z
  have hm : 0 < m := by
    dsimp only [m, n]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < params.N)
  have hnm : n = m + 2 := by dsimp only [m]; ring
  have hell : 0 < ell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hk : 0 < k + 1 := by
    have hk := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).1
    change 1 < k at hk
    linarith
  have hgap := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  change n + 2 < m * k at hgap
  have ha2 : 0 < m * k - 2 := by linarith
  have hme : m * e = m * k - 2 := by dsimp only [e]; field_simp [hm.ne'] <;> ring
  have he1 : 0 < e - 1 := by nlinarith
  have hdelta := ground_inverseVariationFlux_scaled_tendsto hu hN ha w hp2 theta hz hODE
  change Tendsto (fun t : ℝ => inverseVariationFlux params u theta z t / t ^ e) (𝓝[>] 0)
    (𝓝 (-2 * ell ^ (2 / m - 1) * d / (m * (m * k - 2)))) at hdelta
  have ht0 : Tendsto (fun t : ℝ => t ^ (e - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => t ^ (e - 1)) 0 :=
      continuousAt_id.rpow_const (Or.inr he1.le)
    simpa only [Real.zero_rpow he1.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsmall := (hdelta.mul ht0).div (ground_inverse_rw_div_level_tendsto hu hN ha w theta) hm.ne'
  simp only [mul_zero, zero_div] at hsmall
  have hsmall' : Tendsto (fun t : ℝ => inverseVariationFlux params u theta z t /
      (inverseRadius params u theta t * inverseSpeed params u theta t)) (𝓝[>] 0) (𝓝 0) := by
    apply hsmall.congr'
    have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
    have htp := mem_Ioi.mp ht
    have hr := ground_inverseRadius_pos hu w theta htp htA
    have hw := ground_inverseSpeed_pos hu hN ha w theta htp htA
    have hp : t ^ e = t ^ (e - 1) * t := by
      calc
        _ = t ^ ((e - 1) + 1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add htp, Real.rpow_one]
    change ((inverseVariationFlux params u theta z t / t ^ e) * t ^ (e - 1)) /
      (inverseRadius params u theta t * inverseSpeed params u theta t / t) = _
    rw [hp]
    field_simp [htp.ne', hr.ne', hw.ne', (Real.rpow_pos_of_pos htp (e - 1)).ne']
  have hh := ground_inverseVariation_div_radius_tendsto hu hN ha w hp2 theta hz hODE
  have hH := ground_inverse_primitive_second_tail_tendsto hu hN ha w hp2 theta
  have hd := (hdelta.div_const 2).add (hH.mul ((hh.const_mul 2).sub hsmall'))
  have hellpow : ell ^ (2 / m) = ell ^ (2 / m - 1) * ell := by
    calc
      _ = ell ^ ((2 / m - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hell, Real.rpow_one]
  have hc : (-2 * ell ^ (2 / m - 1) * d / (m * (m * k - 2))) / 2 +
      (ell ^ (2 / m) / (m * (k + 1))) * (2 * (d / (m * ell)) - 0) =
      (2 * (m / 2 - n / (k + 1)) / (m ^ 2 * (m * k - 2))) * ell ^ (2 / m - 1) * d := by
    rw [hellpow, hnm]
    field_simp [hm.ne', hk.ne', hell.ne', ha2.ne'] <;> ring
  change Tendsto _ (𝓝[>] 0) (𝓝 ((-2 * ell ^ (2 / m - 1) * d / (m * (m * k - 2))) / 2 +
    (ell ^ (2 / m) / (m * (k + 1))) * (2 * (d / (m * ell)) - 0))) at hd
  rw [hc] at hd
  apply hd.congr'
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have htp := mem_Ioi.mp ht
  have hr := (ground_inverseRadius_pos hu w theta htp htA).ne'
  have hw := (ground_inverseSpeed_pos hu hN ha w theta htp htA).ne'
  have hT := levelJacobiPohozaev_eq_flux (n := n)
    (R := inverseRadius params u theta) (W := inverseSpeed params u theta)
    (F := sourceReaction params) (H := sourcePrimitive params)
    (Z := fun s => z (inverseRadius params u theta s))
    (D := fun s => deriv z (inverseRadius params u theta s)) hr hw
  change (inverseVariationFlux params u theta z t / t ^ e) / 2 +
    ((inverseRadius params u theta t * sourcePrimitive params t / inverseSpeed params u theta t) / t ^ e) *
      (2 * (inverseVariation params u theta z t / inverseRadius params u theta t) -
        inverseVariationFlux params u theta z t /
          (inverseRadius params u theta t * inverseSpeed params u theta t)) = _
  change _ = levelJacobiPohozaev (inverseRadius params u theta) (inverseSpeed params u theta)
    (sourcePrimitive params) (fun s => z (inverseRadius params u theta s) / inverseSpeed params u theta s)
    (inverseJacobiSlope n (inverseRadius params u theta) (inverseSpeed params u theta) (sourceReaction params)
      (fun s => z (inverseRadius params u theta s)) (fun s => deriv z (inverseRadius params u theta s))) t / t ^ e
  rw [hT]
  dsimp only [inverseVariationFlux, inverseVariation, n, m]
  ring

/-- D4's negative tail sign follows from its paid coefficient when the
actual signed tail coefficient is negative. -/
theorem ground_inverseVariationPohozaev_eventually_neg_tail {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hd : variationTailCoefficient params u theta z < 0) :
    ∀ᶠ t in 𝓝[>] 0, inverseVariationPohozaev params u theta z t < 0 := by
  let m : ℝ := (params.N : ℝ) - 2
  let k : ℝ := sourceDensityExponent params
  let c : ℝ := m / 2 - (params.N : ℝ) / (k + 1)
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hbase : 0 < c / (m * (m * k - 2)) :=
    source_second_pohozaev_coefficient_pos hu.isAdmissible hN ha hp2
  have hc : 0 < 2 * c / (m ^ 2 * (m * k - 2)) := by
    have he : 2 * c / (m ^ 2 * (m * k - 2)) =
        (2 / m) * (c / (m * (m * k - 2))) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
      ring
    rw [he]
    exact mul_pos (div_pos (by norm_num) hm) hbase
  have hell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hneg : (2 * c / (m ^ 2 * (m * k - 2))) *
      (tailCoefficient params u) ^ (2 / m - 1) * variationTailCoefficient params u theta z < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hc (Real.rpow_pos_of_pos hell _)) hd
  have htail := (ground_inverseVariationPohozaev_scaled_tendsto hu hN ha w hp2 theta hz hODE).eventually
    (Iio_mem_nhds hneg)
  filter_upwards [htail, self_mem_nhdsWithin] with t ht ht0
  simpa only [zero_mul] using (div_lt_iff₀ (Real.rpow_pos_of_pos (mem_Ioi.mp ht0) _)).mp ht

end TfcTf000.NewtonKernelTailEndpoint
end
end


section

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

noncomputable section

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
end
end


section

/-!
# Actual normalized inverse-Jacobi center signs

F041 / D3. The signs of h and h' come from the normalized regular Jacobi
center and the actual ground inverse speed/radius limit. No center sign,
Taylor expansion, parameter family or second-derivative premise is added.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonKernelCenterSigns

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonLevelPohozaev
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelInverse

/-- The scaled literal h' has its positive normalized center coefficient.
This proof uses the exact quotient derivative and regular first center data. -/
theorem ground_inverseVariation_deriv_scaled_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t) ^ 3 *
      deriv (inverseVariation params u theta z) t) (𝓝[<] potential params u 0)
      (𝓝 ((params.N : ℝ) ^ 2 / (sourceReaction params (potential params u 0)) ^ 2)) := by
  let A : ℝ := potential params u 0
  let R := inverseRadius params u theta
  let W := inverseSpeed params u theta
  let F := sourceReaction params
  let Z : ℝ → ℝ := fun t => z (R t)
  let D : ℝ → ℝ := fun t => deriv z (R t)
  have hn := hu.isAdmissible.N_pos_real
  have hFA : 0 < F A := sourceReaction_pos hu.isAdmissible
    (ground_center_above_sourceLevel hu hN ha w theta)
  have hR := ground_inverseRadius_tendsto_center hu hN ha w theta
  have hZ : Tendsto Z (𝓝[<] A) (𝓝 1) := by
    simpa only [hcenter, Function.comp_def] using hz.regular.continuous.continuousAt.tendsto.comp hR
  have hD : Tendsto D (𝓝[<] A) (𝓝 0) := by
    simpa only [hz.origin_slope, Function.comp_def] using
      (hz.regular.continuous_deriv (by norm_num)).continuousAt.tendsto.comp hR
  have hFl : Tendsto F (𝓝[<] A) (𝓝 (F A)) :=
    (sourceReaction_hasDerivAt hu.isAdmissible
      (ground_center_above_sourceLevel hu hN ha w theta)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hRW := (ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta).inv₀
    (div_pos hFA hn).ne'
  simp only [inv_div] at hRW
  change Tendsto (fun t : ℝ => R t / W t) (𝓝[<] A) (𝓝 ((params.N : ℝ) / F A)) at hRW
  have hd := ((((hR.mul hD).neg).mul (hRW.pow 2)).sub
    ((hZ.mul (hRW.pow 2)).const_mul ((params.N : ℝ) - 1))).add
      ((hFl.mul hZ).mul (hRW.pow 3))
  have hc : -(0 * 0) * ((params.N : ℝ) / F A) ^ 2 -
      ((params.N : ℝ) - 1) * (1 * ((params.N : ℝ) / F A) ^ 2) +
      (F A * 1) * ((params.N : ℝ) / F A) ^ 3 = (params.N : ℝ) ^ 2 / (F A) ^ 2 := by
    field_simp [hFA.ne'] <;> ring
  change Tendsto _ (𝓝[<] A) (𝓝 (-(0 * 0) * ((params.N : ℝ) / F A) ^ 2 -
    ((params.N : ℝ) - 1) * (1 * ((params.N : ℝ) / F A) ^ 2) +
    (F A * 1) * ((params.N : ℝ) / F A) ^ 3)) at hd
  rw [hc] at hd
  apply hd.congr'
  have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t ht ht0
  have hr : R t ≠ 0 := (ground_inverseRadius_pos hu w theta ht0 ht).ne'
  have hw : W t ≠ 0 := (ground_inverseSpeed_pos hu hN ha w theta ht0 ht).ne'
  change -(R t * D t) * (R t / W t) ^ 2 -
      ((params.N : ℝ) - 1) * (Z t * (R t / W t) ^ 2) +
      (F t * Z t) * (R t / W t) ^ 3 =
    (R t) ^ 3 * deriv (inverseVariation params u theta z) t
  rw [(ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht0 ht).deriv]
  change _ = (R t) ^ 3 * inverseJacobiSlope (params.N : ℝ) R W F Z D t
  dsimp only [inverseJacobiSlope]
  field_simp [hr, hw] <;> ring

/-- The actual normalized h and h' are both strictly positive near the
center endpoint, as required by the original D5 comparison. -/
theorem ground_inverseVariation_eventually_pos_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) :
    ∀ᶠ t in 𝓝[<] potential params u 0,
      0 < inverseVariation params u theta z t ∧ 0 < deriv (inverseVariation params u theta z) t := by
  have hn := hu.isAdmissible.N_pos_real
  have hF := sourceReaction_pos hu.isAdmissible (ground_center_above_sourceLevel hu hN ha w theta)
  have hlimit := (ground_inverseVariation_deriv_scaled_tendsto_center hu hN ha w hp2 theta hz hODE hcenter).eventually
    (Ioi_mem_nhds (div_pos (pow_pos hn 2) (pow_pos hF 2)))
  have hZ : Tendsto (fun t : ℝ => z (inverseRadius params u theta t))
      (𝓝[<] potential params u 0) (𝓝 1) := by
    simpa only [hcenter, Function.comp_def] using hz.regular.continuous.continuousAt.tendsto.comp
      (ground_inverseRadius_tendsto_center hu hN ha w theta)
  have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [hlimit, hZ.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    self_mem_nhdsWithin, (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t hd hzt ht ht0
  have hr := ground_inverseRadius_pos hu w theta ht0 ht
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht0 ht
  refine ⟨div_pos hzt hw, ?_⟩
  exact (mul_pos_iff_of_pos_left (pow_pos hr 3)).mp hd

end TfcTf000.NewtonKernelCenterSigns
end
end


section

/-!
# Original inverse-Jacobi sign comparison

F041 / D5. The final statements retain the actual original ground, weighted
C2 Jacobi class and normalized regular center. Last zeros are selected on
compact intervals; no finiteness of the zero set is assumed. The compact
integrating-factor and last-zero helper bodies reuse the already checked
original Newton comparison. All endpoint inputs are actual derived limits.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelSign

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonMonotonicity TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonTail
open TfcTf000.NewtonSubcriticalPohozaev TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient
open TfcTf000.NewtonKernelInverse TfcTf000.NewtonKernelPohozaev TfcTf000.NewtonKernelRepresentation
open TfcTf000.NewtonKernelZeroTail TfcTf000.NewtonKernelCenterEndpoint TfcTf000.NewtonKernelCenterSigns
open TfcTf000.NewtonKernelTailEndpoint

/- Literal reuse of the private compact integrating-factor proof from
NewtonComparisonPropagation; the new actual consumer has opposite forcing. -/
private theorem positive_of_linear_forcing {f A B : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hA : ContinuousOn A (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (A x * f x + B x) x)
    (hB : ∀ x ∈ Ioo a b, 0 < B x) (ha : 0 ≤ f a) : 0 < f b := by
  let P : ℝ → ℝ := fun x => ∫ s in a..x, A s
  let weight : ℝ → ℝ := fun x => Real.exp (-P x)
  have hi : IntervalIntegrable A volume a b := hA.intervalIntegrable_of_Icc hab.le
  have hP : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hweight : ContinuousOn weight (Icc a b) := by
    simpa only [weight, Function.comp_def, Pi.neg_apply] using Real.continuous_exp.comp_continuousOn hP.neg
  have hweighted : ∀ x ∈ Ioo a b,
      HasDerivAt (fun s : ℝ => weight s * f s) (weight x * B x) x := by
    intro x hx
    have hix : IntervalIntegrable A volume a x :=
      (hA.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have hdx : HasDerivAt P (A x) x := intervalIntegral.integral_hasDerivAt_right hix
      ⟨Icc a b, Icc_mem_nhds hx.1 hx.2, hA.integrableOn_Icc.aestronglyMeasurable⟩
      ((hA x ⟨hx.1.le, hx.2.le⟩).continuousAt (Icc_mem_nhds hx.1 hx.2))
    apply (hdx.neg.exp.mul (hd x hx)).congr_deriv
    dsimp only [weight, Pi.neg_apply]
    ring
  have hm : StrictMonoOn (fun x : ℝ => weight x * f x) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hweight.mul hf)
    intro x hx
    have hxi : x ∈ Ioo a b := by simpa only [interior_Icc] using hx
    change 0 < deriv (fun s : ℝ => weight s * f s) x
    rw [(hweighted x hxi).deriv]
    exact mul_pos (Real.exp_pos _) (hB x hxi)
  have hg : 0 < weight b * f b :=
    (mul_nonneg (Real.exp_pos (-P a)).le ha).trans_lt
      (hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (-P b))).mp hg

/- Literal reuse of the private last-zero proof from
NewtonComparisonLastCritical; it uses closedness and compactness, not a
finite-zero assumption. -/
private theorem last_zero_before_negative_endpoint {g : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hcont : ContinuousOn g (Ioo a b))
    (hneg : ∀ᶠ t in 𝓝[<] b, g t < 0) (hzero : g c = 0) :
    ∃ z ∈ Ioo a b, g z = 0 ∧ ∀ t ∈ Ioo z b, g t < 0 := by
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hc.2).mp hneg
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have hcs : c < s := hl.1.trans_lt hls
  have hgs : g s < 0 := hln ⟨hls, hsb⟩
  have hseg : ContinuousOn g (Icc c s) := hcont.mono
    (fun _ ht => ⟨hc.1.trans_le ht.1, ht.2.trans_lt hsb⟩)
  let Z : Set ℝ := Icc c s ∩ g ⁻¹' {0}
  have hZclosed : IsClosed Z := hseg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
  have hcZ : c ∈ Z := ⟨⟨le_rfl, hcs.le⟩, mem_singleton_iff.mpr hzero⟩
  obtain ⟨z, hz, hmax⟩ := hZcompact.exists_isMaxOn ⟨c, hcZ⟩ continuous_id.continuousOn
  have hzc : c ≤ z := hz.1.1
  have hzs : z ≤ s := hz.1.2
  have hgzero : g z = 0 := mem_singleton_iff.mp hz.2
  refine ⟨z, ⟨hc.1.trans_le hzc, hzs.trans_lt hsb⟩, hgzero, ?_⟩
  intro t ht
  by_cases hts : t ≤ s
  · by_contra hnt
    have hgt : 0 ≤ g t := le_of_not_gt hnt
    have htseg : ContinuousOn g (Icc t s) := hcont.mono
      (fun _ hu => ⟨(hc.1.trans_le hzc).trans_le (ht.1.le.trans hu.1), hu.2.trans_lt hsb⟩)
    obtain ⟨k, hk, hgk⟩ := intermediate_value_Icc' hts htseg ⟨hgs.le, hgt⟩
    have hkZ : k ∈ Z := ⟨⟨hzc.trans (ht.1.le.trans hk.1), hk.2⟩, mem_singleton_iff.mpr hgk⟩
    have hkz : k ≤ z := hmax hkZ
    exact (ht.1.trans_le hk.1).not_ge hkz
  · exact hln ⟨hls.trans (lt_of_not_ge hts), ht.2⟩

private theorem derivative_nonpos_of_negative_on_right {g : ℝ → ℝ} {c b k : ℝ}
    (hcb : c < b) (hd : HasDerivAt g k c) (hzero : g c = 0)
    (hneg : ∀ t ∈ Ioo c b, g t < 0) : k ≤ 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hcb).filter_mono nhdsWithin_le_nhds] with t htc htb
  have hct : c < t := mem_Ioi.mp htc
  rw [slope_def_field, hzero, sub_zero]
  exact (div_neg_of_neg_of_pos (hneg t ⟨hct, htb⟩) (sub_pos.mpr hct)).le

private theorem pohozaev_pos_before_positive_center {S T E C : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ Ioo 0 b) (hE : ContinuousOn E (Ioo 0 b)) (hT : ContinuousOn T (Ioo 0 b))
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt T (E x * T x - C x * S x) x)
    (hC : ∀ x ∈ Ioo 0 b, 0 < C x)
    (hS : ∀ x ∈ Ioo a b, 0 < S x) (hcenter : ∀ᶠ t in 𝓝[<] b, 0 < T t) :
    0 < T a := by
  by_contra hnot
  have hnonpos : T a ≤ 0 := le_of_not_gt hnot
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha.2).mp hcenter
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have has : a < s := hl.1.trans_lt hls
  have hpos : 0 < T s := hln ⟨hls, hsb⟩
  have hEseg : ContinuousOn E (Icc a s) := hE.mono
    (fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hsb⟩)
  have hTseg : ContinuousOn (fun t : ℝ => -T t) (Icc a s) := hT.neg.mono
    (fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hsb⟩)
  have hneg : 0 < -T s := positive_of_linear_forcing (f := fun t : ℝ => -T t)
    (A := E) (B := fun t : ℝ => C t * S t) has hEseg hTseg
    (by
      intro x hx
      have hxi : x ∈ Ioo 0 b := ⟨ha.1.trans hx.1, hx.2.trans hsb⟩
      apply (hd x hxi).neg.congr_deriv
      ring)
    (by
      intro x hx
      exact mul_pos (hC x ⟨ha.1.trans hx.1, hx.2.trans hsb⟩)
        (hS x ⟨hx.1, hx.2.trans hsb⟩))
    (neg_nonneg.mpr hnonpos)
  linarith

private theorem slope_pos_of_source_comparison {h S T E B C : ℝ → ℝ} {b : ℝ}
    (hSc : ContinuousOn S (Ioo 0 b)) (hEc : ContinuousOn E (Ioo 0 b))
    (hTc : ContinuousOn T (Ioo 0 b))
    (hTd : ∀ x ∈ Ioo 0 b, HasDerivAt T (E x * T x - C x * S x) x)
    (hCp : ∀ x ∈ Ioo 0 b, 0 < C x) (hBp : ∀ x ∈ Ioo 0 b, 0 < B x)
    (hSd : ∀ x ∈ Ioo 0 b, S x = 0 → HasDerivAt S (-(B x * h x)) x)
    (hTcritical : ∀ x ∈ Ioo 0 b, S x = 0 → ∃ d : ℝ, 0 < d ∧ T x = h x * d)
    (hScenter : ∀ᶠ t in 𝓝[<] b, 0 < S t)
    (hTcenter : ∀ᶠ t in 𝓝[<] b, 0 < T t) : ∀ x ∈ Ioo 0 b, 0 < S x := by
  intro a ha
  by_contra hnot
  have hsa : S a ≤ 0 := le_of_not_gt hnot
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha.2).mp hScenter
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have has : a < s := hl.1.trans_lt hls
  have hss : 0 < S s := hln ⟨hls, hsb⟩
  have hseg : ContinuousOn S (Icc a s) := hSc.mono
    (fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hsb⟩)
  obtain ⟨d, hd, hdzero⟩ := intermediate_value_Icc has.le hseg ⟨hsa, hss.le⟩
  have hdI : d ∈ Ioo 0 b := ⟨ha.1.trans_le hd.1, hd.2.trans_lt hsb⟩
  have hgcenter : ∀ᶠ t in 𝓝[<] b, -S t < 0 := hScenter.mono (fun _ ht => by linarith)
  have hgzero : -S d = 0 := by rw [hdzero]; ring
  obtain ⟨c, hc, hczero, hcneg⟩ := last_zero_before_negative_endpoint hdI hSc.neg hgcenter hgzero
  have hSzero : S c = 0 := neg_eq_zero.mp hczero
  have hSafter : ∀ t ∈ Ioo c b, 0 < S t := by
    intro t ht
    have hneg := hcneg t ht
    change -S t < 0 at hneg
    linarith
  have hgderiv : HasDerivAt (fun t : ℝ => -S t) (B c * h c) c := by
    apply (hSd c hc hSzero).neg.congr_deriv
    ring
  have hprod : B c * h c ≤ 0 := derivative_nonpos_of_negative_on_right hc.2 hgderiv hczero hcneg
  have hhnonpos : h c ≤ 0 := nonpos_of_mul_nonpos_right hprod (hBp c hc)
  obtain ⟨d0, hd0, hTvalue⟩ := hTcritical c hc hSzero
  have hTnonpos : T c ≤ 0 := by
    rw [hTvalue]
    exact mul_nonpos_of_nonpos_of_nonneg hhnonpos hd0.le
  have hTpos : 0 < T c :=
    pohozaev_pos_before_positive_center hc hEc hTc hTd hCp hSafter hTcenter
  linarith

private theorem actual_pohozaev_coefficient_continuousOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    ContinuousOn (fun t : ℝ => sourceReaction params t / (inverseSpeed params u theta t) ^ 2)
      (Ioo 0 (potential params u 0)) := by
  intro t ht
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht.1
  exact (((sourceReaction_hasDerivAt hu.isAdmissible hsl).continuousAt).div
    ((ground_inverseSpeed_hasDerivAt hu hN ha w theta hsl ht.2).continuousAt.pow 2)
    (pow_ne_zero 2 (ground_inverseSpeed_pos hu hN ha w theta ht.1 ht.2).ne')).continuousWithinAt

private theorem actual_pohozaev_continuousOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    ContinuousOn (inverseVariationPohozaev params u theta z) (Ioo 0 (potential params u 0)) := by
  intro t ht
  exact (ground_inverseVariationPohozaev_hasDerivAt hu hN ha w hp2 theta hz hODE ht.1 ht.2).continuousAt.continuousWithinAt

private theorem actual_pohozaev_forcing_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < 2 * sourceReaction params t * actualInverseY params u theta t / inverseSpeed params u theta t := by
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
  exact div_pos (mul_pos (mul_pos (by norm_num) (sourceReaction_pos hu.isAdmissible hsl))
    (ground_inverseY_pos hu hN ha w theta hsl htA)) (ground_inverseSpeed_pos hu hN ha w theta ht htA)

private theorem actual_pohozaev_hasDerivAt_slope {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseVariationPohozaev params u theta z)
      (sourceReaction params t / (inverseSpeed params u theta t) ^ 2 *
          inverseVariationPohozaev params u theta z t -
        (2 * sourceReaction params t * actualInverseY params u theta t / inverseSpeed params u theta t) *
          inverseVariationSlope params u theta z t) t := by
  have hd := ground_inverseVariationPohozaev_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA
  rw [(ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA).deriv] at hd
  exact hd

/-- A normalized actual Jacobi solution has h'>0 at every original
interior level. A last zero of h' would give nonpositive T and contradict
its paid positive center limit through the exact negative forcing. -/
theorem ground_inverseVariationSlope_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseVariationSlope params u theta z t := by
  let h := inverseVariation params u theta z
  let S := inverseVariationSlope params u theta z
  let T := inverseVariationPohozaev params u theta z
  let E : ℝ → ℝ := fun s => sourceReaction params s / (inverseSpeed params u theta s) ^ 2
  let B : ℝ → ℝ := fun s => ((params.N : ℝ) - 1) /
    ((inverseRadius params u theta s) ^ 2 * (inverseSpeed params u theta s) ^ 2)
  let C : ℝ → ℝ := fun s => 2 * sourceReaction params s * actualInverseY params u theta s /
    inverseSpeed params u theta s
  have hSc : ContinuousOn S (Ioo 0 (potential params u 0)) := by
    intro s hs
    exact (ground_inverseVariationSlope_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2).continuousAt.continuousWithinAt
  have hBp : ∀ s ∈ Ioo 0 (potential params u 0), 0 < B s := by
    intro s hs
    have hn : (1 : ℝ) < params.N := by exact_mod_cast (by omega : 1 < params.N)
    exact div_pos (sub_pos.mpr hn)
      (mul_pos (pow_pos (ground_inverseRadius_pos hu w theta hs.1 hs.2) 2)
        (pow_pos (ground_inverseSpeed_pos hu hN ha w theta hs.1 hs.2) 2))
  have hSd : ∀ s ∈ Ioo 0 (potential params u 0), S s = 0 → HasDerivAt S (-(B s * h s)) s := by
    intro s hs hszero
    have hd := ground_inverseVariationSlope_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2
    change HasDerivAt S (_ * S s - ((params.N : ℝ) - 1) * h s /
      ((inverseRadius params u theta s) ^ 2 * (inverseSpeed params u theta s) ^ 2)) s at hd
    rw [hszero, mul_zero, zero_sub] at hd
    apply hd.congr_deriv
    dsimp only [B]
    ring
  have hTcritical : ∀ s ∈ Ioo 0 (potential params u 0), S s = 0 →
      ∃ d : ℝ, 0 < d ∧ T s = h s * d := by
    intro s hs hszero
    have hderiv : deriv (inverseVariation params u theta z) s = 0 := by
      rw [(ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2).deriv]
      exact hszero
    have hcritical := ground_inverseVariationPohozaev_at_critical hu hN ha w hp2 theta hz hODE hs.1 hs.2 hderiv
    exact ⟨inverseSpeed params u theta s / 2 + sourcePrimitive params s / inverseSpeed params u theta s,
      hcritical.2, hcritical.1⟩
  have hScenter : ∀ᶠ s in 𝓝[<] potential params u 0, 0 < S s := by
    have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [ground_inverseVariation_eventually_pos_center hu hN ha w hp2 theta hz hODE hcenter,
      self_mem_nhdsWithin, (eventually_gt_nhds hA).filter_mono nhdsWithin_le_nhds] with s hs hsA hs0
    change 0 < inverseVariationSlope params u theta z s
    rw [← (ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE hs0 hsA).deriv]
    exact hs.2
  exact slope_pos_of_source_comparison hSc
    (actual_pohozaev_coefficient_continuousOn hu hN ha w hp2 theta)
    (actual_pohozaev_continuousOn hu hN ha w hp2 theta hz hODE)
    (fun s hs => actual_pohozaev_hasDerivAt_slope hu hN ha w hp2 theta hz hODE hs.1 hs.2)
    (fun s hs => actual_pohozaev_forcing_pos hu hN ha w hp2 theta hs.1 hs.2) hBp hSd hTcritical hScenter
    (ground_inverseVariationPohozaev_eventually_pos_center hu hN ha w hp2 theta hz hODE hcenter) t ⟨ht, htA⟩

/-- Literal normalized h' positivity, with no prescribed derivative sign. -/
theorem ground_inverseVariation_deriv_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < deriv (inverseVariation params u theta z) t := by
  rw [(ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA).deriv]
  exact ground_inverseVariationSlope_pos hu hN ha w hp2 theta hz hODE hcenter ht htA

/-- With the actual strictly positive slope, the negative forcing and the
positive center endpoint imply T>0 on every original interior level. -/
theorem ground_inverseVariationPohozaev_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseVariationPohozaev params u theta z t := by
  exact pohozaev_pos_before_positive_center ⟨ht, htA⟩
    (actual_pohozaev_coefficient_continuousOn hu hN ha w hp2 theta)
    (actual_pohozaev_continuousOn hu hN ha w hp2 theta hz hODE)
    (fun s hs => actual_pohozaev_hasDerivAt_slope hu hN ha w hp2 theta hz hODE hs.1 hs.2)
    (fun s hs => actual_pohozaev_forcing_pos hu hN ha w hp2 theta hs.1 hs.2)
    (fun s hs => ground_inverseVariationSlope_pos hu hN ha w hp2 theta hz hODE hcenter (ht.trans hs.1) hs.2)
    (ground_inverseVariationPohozaev_eventually_pos_center hu hN ha w hp2 theta hz hODE hcenter)

/-- Actual D5: the normalized inverse variation is positive at every
original level. Its negative possibility would force dell<0 and the
already paid negative T tail, contradicting the previous literal T sign. -/
theorem ground_inverseVariation_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseVariation params u theta z t := by
  have hcont : ContinuousOn (inverseVariation params u theta z) (Ioo 0 (potential params u 0)) := by
    intro s hs
    exact (ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (inverseVariation params u theta z) (Ioo 0 (potential params u 0)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont
    intro s hs
    have hsi : s ∈ Ioo 0 (potential params u 0) := interior_subset hs
    exact ground_inverseVariation_deriv_pos hu hN ha w hp2 theta hz hODE hcenter hsi.1 hsi.2
  by_contra hnot
  have hnonpos : inverseVariation params u theta z t ≤ 0 := le_of_not_gt hnot
  have hlead := ground_inverseVariation_div_radius_tendsto hu hN ha w hp2 theta hz hODE
  have htailnonpos : variationTailCoefficient params u theta z /
      (((params.N : ℝ) - 2) * tailCoefficient params u) ≤ 0 := by
    apply le_of_tendsto hlead
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs0 hst
    have hsp := mem_Ioi.mp hs0
    have hneg : inverseVariation params u theta z s < 0 :=
      (hmono ⟨hsp, hst.trans htA⟩ ⟨ht, htA⟩ hst).trans_le hnonpos
    exact div_nonpos_of_nonpos_of_nonneg hneg.le (ground_inverseRadius_pos hu w theta hsp (hst.trans htA)).le
  have hm : 0 < (params.N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hdle : variationTailCoefficient params u theta z ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ (mul_pos hm hell)).mp htailnonpos
  have hnonzero : ∃ r ≥ 0, z r ≠ 0 := ⟨0, le_rfl, by rw [hcenter]; norm_num⟩
  have hdne := ground_jacobi_tailCoefficient_ne_zero hu hN ha w hp2 theta hz hODE hnonzero
  have hdneg : variationTailCoefficient params u theta z < 0 := by
    rcases lt_or_eq_of_le hdle with hlt | heq
    · exact hlt
    · exact False.elim (hdne heq)
  have hTneg := ground_inverseVariationPohozaev_eventually_neg_tail hu hN ha w hp2 theta hz hODE hdneg
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  have hint : ∀ᶠ s in 𝓝[>] 0, s ∈ Ioo 0 (potential params u 0) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with s hs0 hsA
    exact ⟨mem_Ioi.mp hs0, hsA⟩
  obtain ⟨s, hsneg, hs⟩ := (hTneg.and hint).exists
  have hspos := ground_inverseVariationPohozaev_pos hu hN ha w hp2 theta hz hODE hcenter hs.1 hs.2
  linarith

/-- The actual normalized Jacobi radial profile is positive at every
nonnegative physical radius, not merely on an abstract level interval. -/
theorem ground_normalized_jacobi_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {r : ℝ} (hr : 0 ≤ r) : 0 < z r := by
  rcases hr.eq_or_lt with hrzero | hrpos
  · rw [← hrzero, hcenter]
    norm_num
  · have ht : 0 < rayPotential params u theta r := hu.isSolution.potential_pos hu.isAdmissible _
    have htA : rayPotential params u theta r < potential params u 0 :=
      ground_potential_center_gt hu hN ha w theta hrpos
    have hp := ground_inverseVariation_pos hu hN ha w hp2 theta hz hODE hcenter ht htA
    have hw := ground_inverseSpeed_pos hu hN ha w theta ht htA
    change 0 < z (inverseRadius params u theta (rayPotential params u theta r)) /
      inverseSpeed params u theta (rayPotential params u theta r) at hp
    have hzr : 0 < z (inverseRadius params u theta (rayPotential params u theta r)) := by
      simpa only [zero_mul] using (lt_div_iff₀ hw).mp hp
    simpa only [ground_inverseRadius_left hu hN ha w theta hr] using hzr

end TfcTf000.NewtonKernelSign
end
end
