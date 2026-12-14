import Conjectures.Tfc.Tf026.N07NewtonKernelRepresentation
import Conjectures.Tfc.Tf026.N07NewtonSubcriticalTailInputs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
