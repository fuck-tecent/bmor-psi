import Conjectures.Tfc.Tf009.NewtonCenterUniqueness
import Conjectures.Tfc.Tf009.NewtonComparisonEquations
import Conjectures.Tfc.Tf009.NewtonComparisonLastCritical
import Conjectures.Tfc.Tf009.NewtonSubcriticalTailInputs
import Conjectures.Tfc.Tf009.NewtonTailUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original subcritical second Newton tails

F027 / G4c, before changing from radius to potential level. The relative
actual density error is integrated against each absolutely convergent
power tail. The full common sourceRatio K is untouched. No second-tail
coefficient, asymptotic derivative or relative density error is assumed
in an original-ground consumer.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonSecondTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonInverseRadius TfcTf000.NewtonTail
open TfcTf000.NewtonSubcriticalTailInputs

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

private theorem ground_reaction_weighted_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun s : ℝ => s * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) := by
  have hm := solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w
  have ht := solution_radialTail_integrable hu.isSolution hu.isAdmissible hN w
  refine ⟨hm.congr_fun ?_ measurableSet_Ioi, ht.congr_fun ?_ measurableSet_Ioi⟩
  · intro s hs
    exact congrArg (fun y : ℝ => s ^ ((params.N : ℝ) - 1) * y)
      (ground_density_eq_reaction hu w theta hs (Or.inl hp2))
  · intro s hs
    exact congrArg (fun y : ℝ => s * y)
      (ground_density_eq_reaction hu w theta hs (Or.inl hp2))

/-- The actual remaining radial mass has the source's precise G4c coefficient. -/
theorem ground_remaining_mass_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ)) *
      (∫ s in Ioi r, s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)))
      atTop (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ)))) := by
  have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  have hbound : ((params.N : ℝ) - 1) + 1 < ((params.N : ℝ) - 2) * sourceDensityExponent params := by linarith
  have ht := power_tail_scaled_tendsto hbound
    (ground_reaction_weighted_integrable hu hN w hp2 theta).1
    (ground_sourceReaction_scaled_tendsto hu hN ha w hp2 theta)
  simpa only [show ((params.N : ℝ) - 2) * sourceDensityExponent params - ((params.N : ℝ) - 1) - 1 =
    ((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ) by ring] using ht

/-- The second tail integral is paid by the same actual density asymptotic. -/
theorem ground_reaction_tail_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - 2) *
      (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s)))
      atTop (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) := by
  have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  have hn : (0 : ℝ) < params.N := hu.isAdmissible.N_pos_real
  have hbound : (1 : ℝ) + 1 < ((params.N : ℝ) - 2) * sourceDensityExponent params := by linarith
  have hi : IntegrableOn (fun s : ℝ => s ^ (1 : ℝ) * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) := by
    simpa only [Real.rpow_one] using (ground_reaction_weighted_integrable hu hN w hp2 theta).2
  have ht := power_tail_scaled_tendsto hbound hi (ground_sourceReaction_scaled_tendsto hu hN ha w hp2 theta)
  simpa only [Real.rpow_one, show ((params.N : ℝ) - 2) * sourceDensityExponent params - 1 - 1 =
    ((params.N : ℝ) - 2) * sourceDensityExponent params - 2 by ring] using ht

/-- G4.3 for the literal original Gamma potential, in a normalized remainder
form. The displayed coefficient and remainder are derived, not supplied. -/
theorem ground_potential_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - 2) *
      (tailCoefficient params u * r ^ (2 - (params.N : ℝ)) - rayPotential params u theta r))
      atTop (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ)) /
          (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) := by
  let n : ℝ := params.N
  let a : ℝ := (n - 2) * sourceDensityExponent params
  let ell : ℝ := tailCoefficient params u
  have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < params.N)
  have hna : n < a := by
    have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
    change n + 2 < a at h
    linarith
  have hlim := ((ground_remaining_mass_scaled_tendsto hu hN ha w hp2 theta).sub
    (ground_reaction_tail_scaled_tendsto hu hN ha w hp2 theta)).div_const (n - 2)
  have hcoeff : (ell ^ sourceDensityExponent params / (a - n) - ell ^ sourceDensityExponent params / (a - 2)) / (n - 2) =
      ell ^ sourceDensityExponent params / (a - n) / (a - 2) := by
    field_simp [(sub_pos.mpr hn).ne', (sub_pos.mpr hna).ne', (sub_pos.mpr (hn.trans hna)).ne'] <;> ring
  change Tendsto _ atTop (𝓝 ((ell ^ sourceDensityExponent params / (a - n) - ell ^ sourceDensityExponent params / (a - 2)) / (n - 2))) at hlim
  rw [hcoeff] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hi := ground_subcritical_volterra hu hN ha w hp2 theta hr
  have hinputs := ground_reaction_weighted_integrable hu hN w hp2 theta
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := fun s hs => hr.trans hs
  have hm := hinputs.1.mono_set hsub
  have ht := hinputs.2.mono_set hsub
  have hInt : (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * sourceReaction params (rayPotential params u theta s)) =
      r ^ (2 - n) * (∫ s in Ioi r, s ^ (n - 1) * sourceReaction params (rayPotential params u theta s)) -
        (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s)) := by
    calc
      _ = ∫ s in Ioi r, r ^ (2 - n) * (s ^ (n - 1) * sourceReaction params (rayPotential params u theta s)) -
          s * sourceReaction params (rayPotential params u theta s) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        ring
      _ = _ := by rw [integral_sub (hm.const_mul _) ht, integral_const_mul]
  have hpow : r ^ (a - 2) * r ^ (2 - n) = r ^ (a - n) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  change (r ^ (a - n) * (∫ s in Ioi r, s ^ (n - 1) * sourceReaction params (rayPotential params u theta s)) -
    r ^ (a - 2) * (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s))) / (n - 2) =
      r ^ (a - 2) * (ell * r ^ (2 - n) - rayPotential params u theta r)
  rw [hi.2, hInt]
  calc
    _ = r ^ (a - 2) * ((r ^ (2 - n) *
        (∫ s in Ioi r, s ^ (n - 1) * sourceReaction params (rayPotential params u theta s)) -
          (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s))) / (n - 2)) := by
      calc
        _ = ((r ^ (a - 2) * r ^ (2 - n)) *
          (∫ s in Ioi r, s ^ (n - 1) * sourceReaction params (rayPotential params u theta s)) -
            r ^ (a - 2) * (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s))) / (n - 2) := by rw [hpow]
        _ = _ := by ring
    _ = _ := by ring

/-- The flux-minus-leading-value tail required for G4c is obtained from
actual differentiation and the Newton tail integral, not by differentiating
an asymptotic remainder. -/
theorem ground_flux_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - 2) *
      (r * deriv (rayPotential params u theta) r + ((params.N : ℝ) - 2) * rayPotential params u theta r))
      atTop (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) := by
  apply (ground_reaction_tail_scaled_tendsto hu hN ha w hp2 theta).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hn : 2 < (params.N : ℝ) := by exact_mod_cast (by omega : 2 < params.N)
  have hpow : r * r ^ (1 - (params.N : ℝ)) = r ^ (2 - (params.N : ℝ)) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (1 - (params.N : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring
  have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [norm_positive_smul_sphere theta hr]; exact hr)
  have hV : rayPotential params u theta r = radialPotential params.N (fun s => |w.radial s| ^ params.p) r := by
    change potential params u (r • theta.1) = _
    rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx, norm_positive_smul_sphere theta hr]
  have hD : deriv (rayPotential params u theta) r = radialSlope params.N (fun s => |w.radial s| ^ params.p) r :=
    (solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hr).deriv
  have htail : radialTail (fun s => |w.radial s| ^ params.p) r =
      (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact congrArg (fun y : ℝ => s * y) (ground_density_eq_reaction hu w theta (hr.trans hs) (Or.inl hp2))
  have heq : r * deriv (rayPotential params u theta) r + ((params.N : ℝ) - 2) * rayPotential params u theta r =
      (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s)) := by
    rw [hD, hV, radialSlope, radialPotential, ← htail]
    have hden := (sub_pos.mpr hn).ne'
    calc
      _ = -(r * r ^ (1 - (params.N : ℝ))) * radialMass params.N (fun s => |w.radial s| ^ params.p) r +
          (r ^ (2 - (params.N : ℝ)) * radialMass params.N (fun s => |w.radial s| ^ params.p) r +
            radialTail (fun s => |w.radial s| ^ params.p) r) := by
        field_simp [hden] <;> ring
      _ = _ := by rw [hpow]; ring
  exact congrArg (fun x : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - 2) * x) heq.symm

end TfcTf000.NewtonSecondTail
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original inverse-level second tails with the full common K retained

F027 / G4c, G4.4 and the endpoint input of G5a. Every inverse substitution
uses the actual inverse and its proved right identity. The second flux is
supplied by the actual Newton integral. No rate for K is assumed: the full
literal sourceRatio cancels exactly only in the actual two-profile difference.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInverseSecondTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonSourceAsymptotics
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonTail
open TfcTf000.NewtonSecondTail TfcTf000.NewtonSubcriticalTailInputs
open TfcTf000.NewtonPohozaev TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonComparisonEquations

private theorem ground_inverse_scaled_level_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) * t)
      (𝓝[>] 0) (𝓝 (tailCoefficient params u)) := by
  have h := (solution_potential_scaled_tendsto hu.isSolution hu.isAdmissible hN ha w theta).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  change (inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) *
    rayPotential params u theta (inverseRadius params u theta t) = _
  rw [(ground_inverseRadius_mem_and_right hu w theta (mem_Ioi.mp ht) htA.le).2]

/-- The exact actual inverse first-tail powers, including the two radius
powers required by G4c. This is an actual inverse substitution. -/
theorem ground_inverse_radius_power_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) (b : ℝ) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t) ^ b * t ^ (b / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u) ^ (b / ((params.N : ℝ) - 2)))) := by
  have hn : 0 < (params.N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have h := (ground_inverse_scaled_level_tendsto hu hN ha w theta).rpow_const
    (p := b / ((params.N : ℝ) - 2)) (Or.inl (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne')
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have hr := ground_inverseRadius_pos hu w theta (mem_Ioi.mp ht) htA
  rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) (mem_Ioi.mp ht).le, ← Real.rpow_mul hr.le,
    show ((params.N : ℝ) - 2) * (b / ((params.N : ℝ) - 2)) = b by field_simp [hn.ne']]

private theorem ground_radial_flux_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 2) * (r * (-deriv (rayPotential params u theta) r)))
      atTop (𝓝 (((params.N : ℝ) - 2) * tailCoefficient params u)) := by
  have h := solution_potential_flux_tendsto hu.isSolution hu.isAdmissible hN ha w theta
  have hm : (params.N : ℝ) - 2 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))).ne'
  have hw := (angularFactor_pos hN).ne'
  have hcoeff : ((∫ y, absPow params.p u y ∂lebesgue params.N) / angularFactor params.N) =
      ((params.N : ℝ) - 2) * tailCoefficient params u := by
    unfold tailCoefficient
    field_simp [hm, hw] <;> ring
  rw [hcoeff] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpow : r ^ ((params.N : ℝ) - 2) * r = r ^ ((params.N : ℝ) - 1) := by
    calc
      _ = r ^ ((params.N : ℝ) - 2) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring
  change -r ^ ((params.N : ℝ) - 1) * deriv (rayPotential params u theta) r = _
  rw [← hpow]
  ring

/-- The actual level flux has its first ratio m; no asymptotic derivative
of an assumed expansion is used. -/
theorem ground_inverse_rw_div_level_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => inverseRadius params u theta t * inverseSpeed params u theta t / t)
      (𝓝[>] 0) (𝓝 ((params.N : ℝ) - 2)) := by
  have h := ((ground_radial_flux_scaled_tendsto hu hN ha w theta).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)).div
      (ground_inverse_scaled_level_tendsto hu hN ha w theta)
      (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne'
  rw [mul_div_cancel_right₀ _ (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne'] at h
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have hr := ground_inverseRadius_pos hu w theta (mem_Ioi.mp ht) htA
  change ((inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) *
    (inverseRadius params u theta t * (-deriv (rayPotential params u theta) (inverseRadius params u theta t)))) /
      ((inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) * t) =
        inverseRadius params u theta t * (-deriv (rayPotential params u theta) (inverseRadius params u theta t)) / t
  field_simp [(Real.rpow_pos_of_pos hr ((params.N : ℝ) - 2)).ne', (mem_Ioi.mp ht).ne'] <;> ring

/-- The actual second flux coefficient after the original inverse substitution. -/
theorem ground_inverse_flux_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (((params.N : ℝ) - 2) * t -
      inverseRadius params u theta t * inverseSpeed params u theta t) /
        t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2)) /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) := by
  let m : ℝ := (params.N : ℝ) - 2
  let k : ℝ := sourceDensityExponent params
  let ell : ℝ := tailCoefficient params u
  let e : ℝ := k - 2 / m
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hell : 0 < ell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hden := (ground_inverse_scaled_level_tendsto hu hN ha w theta).rpow_const
    (p := e) (Or.inl hell.ne')
  have h := ((ground_flux_second_tail_tendsto hu hN ha w hp2 theta).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)).div hden (Real.rpow_pos_of_pos hell e).ne'
  have hcoeff : ell ^ k / (m * k - 2) / ell ^ e = ell ^ (2 / m) / (m * k - 2) := by
    calc
      _ = (ell ^ k / ell ^ e) / (m * k - 2) := by ring
      _ = ell ^ (k - e) / (m * k - 2) :=
        congrArg (fun x : ℝ => x / (m * k - 2)) (Real.rpow_sub hell k e).symm
      _ = _ := by rw [show k - e = 2 / m by dsimp only [e]; ring]
  change Tendsto _ (𝓝[>] 0) (𝓝 (ell ^ k / (m * k - 2) / ell ^ e)) at h
  rw [hcoeff] at h
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have ht0 := mem_Ioi.mp ht
  have hr := ground_inverseRadius_pos hu w theta ht0 htA
  have hv := (ground_inverseRadius_mem_and_right hu w theta ht0 htA.le).2
  have he : m * e = m * k - 2 := by dsimp only [e]; field_simp [hm.ne'] <;> ring
  have hpow : ((inverseRadius params u theta t) ^ m * t) ^ e =
      (inverseRadius params u theta t) ^ (m * k - 2) * t ^ e := by
    rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) ht0.le, ← Real.rpow_mul hr.le, he]
  dsimp only [Function.comp_def]
  change ((inverseRadius params u theta t) ^ (m * k - 2) *
      (inverseRadius params u theta t * deriv (rayPotential params u theta) (inverseRadius params u theta t) +
        m * rayPotential params u theta (inverseRadius params u theta t))) /
        ((inverseRadius params u theta t) ^ m * t) ^ e = _
  rw [hv, hpow]
  change _ = (m * t - inverseRadius params u theta t * (-deriv (rayPotential params u theta) (inverseRadius params u theta t))) / t ^ e
  field_simp [(Real.rpow_pos_of_pos hr (m * k - 2)).ne', (Real.rpow_pos_of_pos ht0 e).ne'] <;> ring

/-- The actual inverse primitive term has the source's coefficient; the
common K still has not been approximated. -/
theorem ground_inverse_primitive_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t * sourcePrimitive params t /
      inverseSpeed params u theta t) / t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2)) /
        (((params.N : ℝ) - 2) * (sourceDensityExponent params + 1)))) := by
  let m : ℝ := (params.N : ℝ) - 2
  let k : ℝ := sourceDensityExponent params
  let e : ℝ := k - 2 / m
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hH : Tendsto (fun t : ℝ => sourcePrimitive params t / t ^ (k + 1))
      (𝓝[>] 0) (𝓝 (1 / (k + 1))) := by
    have h := sourcePrimitive_scaled_tendsto_zero hu.isAdmissible hp2
    rw [sourcePrimitiveExponent_eq_density_add_one hp2] at h
    have hc : (2 - params.p) / 2 = 1 / (k + 1) := by
      dsimp only [k, sourceDensityExponent]
      field_simp [(sub_pos.mpr hp2).ne'] <;> ring
    rwa [hc] at h
  have hR2 := ground_inverse_radius_power_scaled_tendsto hu hN ha w theta (2 : ℝ)
  have h := (hR2.mul hH).div (ground_inverse_rw_div_level_tendsto hu hN ha w theta) hm.ne'
  have hcoeff : (tailCoefficient params u) ^ (2 / m) * (1 / (k + 1)) / m =
      (tailCoefficient params u) ^ (2 / m) / (m * (k + 1)) := by
    simp only [div_eq_mul_inv, one_div, mul_inv_rev]
    ring
  change Tendsto _ (𝓝[>] 0) (𝓝 ((tailCoefficient params u) ^ (2 / m) * (1 / (k + 1)) / m)) at h
  rw [hcoeff] at h
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have ht0 := mem_Ioi.mp ht
  have hr := ground_inverseRadius_pos hu w theta ht0 htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht0 htA
  have hpow : t ^ e * t ^ (2 / m) * t = t ^ (k + 1) := by
    calc
      _ = t ^ (e + 2 / m) * t ^ (1 : ℝ) := by rw [← Real.rpow_add ht0, Real.rpow_one]
      _ = t ^ (k + 1) := by rw [← Real.rpow_add ht0]; congr 1; dsimp only [e]; ring
  change ((inverseRadius params u theta t) ^ (2 : ℝ) * t ^ (2 / m)) *
    (sourcePrimitive params t / t ^ (k + 1)) /
      (inverseRadius params u theta t * inverseSpeed params u theta t / t) = _
  rw [Real.rpow_two, ← hpow]
  field_simp [hr.ne', hw.ne', ht0.ne', (Real.rpow_pos_of_pos ht0 e).ne',
    (Real.rpow_pos_of_pos ht0 (2 / m)).ne'] <;> ring

/-- Actual positivity of the coefficient c/(m(mk-2)) in the unchanged
strict admissible source range, including all N>=3. -/
theorem source_second_pohozaev_coefficient_pos {params : Parameters}
    (hp : params.IsAdmissible) (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p < 2) :
    0 < (((params.N : ℝ) - 2) / 2 - (params.N : ℝ) / (sourceDensityExponent params + 1)) /
      (((params.N : ℝ) - 2) * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2)) := by
  have hn : 2 < (params.N : ℝ) := by exact_mod_cast (by omega : 2 < params.N)
  have hk := (sourceDensityExponent_subcritical_bounds hp hN ha hp2).1
  have hb := (sourceDensityExponent_subcritical_bounds hp hN ha hp2).2
  have he : 0 < sourceDensityExponent params + 1 := by linarith
  have hc : (params.N : ℝ) / (sourceDensityExponent params + 1) < ((params.N : ℝ) - 2) / 2 := by
    apply (div_lt_iff₀ he).mpr
    nlinarith
  exact div_pos (sub_pos.mpr hc) (mul_pos (sub_pos.mpr hn) (by linarith))

/-- G4.4 in its precise common-K-retaining form. Neither K nor any of its
higher source terms is discarded into the mass-order remainder. -/
theorem ground_inverseY_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (actualInverseY params u theta t - ((params.N : ℝ) - 2) * t / 2 +
      (params.N : ℝ) * sourceRatio params t) /
        t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 (((((params.N : ℝ) - 2) / 2 - (params.N : ℝ) / (sourceDensityExponent params + 1)) /
        (((params.N : ℝ) - 2) * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) *
          (tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2)))) := by
  let n : ℝ := params.N
  let m : ℝ := n - 2
  let k : ℝ := sourceDensityExponent params
  let ell : ℝ := tailCoefficient params u
  have hm : 0 < m := by
    dsimp only [m, n]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hk : 0 < k + 1 := by have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).1; dsimp only [k]; linarith
  have ha2 : 0 < m * k - 2 := by
    have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
    change n + 2 < m * k at h
    have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < params.N)
    linarith
  have h := ((ground_inverse_flux_second_tail_tendsto hu hN ha w hp2 theta).neg.div_const 2).add
    (ground_inverse_primitive_second_tail_tendsto hu hN ha w hp2 theta)
  have hcoeff : -(ell ^ (2 / m) / (m * k - 2)) / 2 + ell ^ (2 / m) / (m * (k + 1)) =
      (m / 2 - n / (k + 1)) / (m * (m * k - 2)) * ell ^ (2 / m) := by
    rw [show n = m + 2 by dsimp only [m]; ring]
    field_simp [hm.ne', hk.ne', ha2.ne'] <;> ring
  change Tendsto _ (𝓝[>] 0) (𝓝 (-(ell ^ (2 / m) / (m * k - 2)) / 2 + ell ^ (2 / m) / (m * (k + 1)))) at h
  rw [hcoeff] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (-((m * t - inverseRadius params u theta t * inverseSpeed params u theta t) /
      t ^ (k - 2 / m))) / 2 +
        (inverseRadius params u theta t * sourcePrimitive params t / inverseSpeed params u theta t) /
          t ^ (k - 2 / m) = _
  dsimp only [actualInverseY, levelY]
  ring

/-- The full shared K cancels exactly in the actual difference. This is
the literal mass-dependent endpoint coefficient used by G5a. -/
theorem ground_pohozaevDifference_second_tail_tendsto {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) :
    Tendsto (fun t : ℝ => pohozaevDifference params u1 u2 theta1 theta2 t /
      t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 (((((params.N : ℝ) - 2) / 2 - (params.N : ℝ) / (sourceDensityExponent params + 1)) /
        (((params.N : ℝ) - 2) * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) *
          ((tailCoefficient params u1) ^ (2 / ((params.N : ℝ) - 2)) -
            (tailCoefficient params u2) ^ (2 / ((params.N : ℝ) - 2))))) := by
  have h := (ground_inverseY_second_tail_tendsto hu1 hN ha w1 hp2 theta1).sub
    (ground_inverseY_second_tail_tendsto hu2 hN ha w2 hp2 theta2)
  rw [← mul_sub] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [pohozaevDifference]
  ring

end TfcTf000.NewtonInverseSecondTail
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original subcritical TF-002 comparison closure

F027 / G5a. The actual all-interior derivative sign gives the weak order of
actual tail coefficients. Equal coefficients are excluded by the proved
G4a contraction. G4.4 with its whole shared K retained then pays positive
Delta at an actual small interior level; propagation on finite intervals
contradicts its actual negative smaller-center limit. Every profile input
is an unchanged original ground state and its exact weak radial witness.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonSubcriticalUniqueness

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonTail
open TfcTf000.NewtonComparisonEquations TfcTf000.NewtonComparisonForcing TfcTf000.NewtonComparisonPropagation
open TfcTf000.NewtonComparisonLastCritical TfcTf000.NewtonSourceAsymptotics
open TfcTf000.NewtonTailUniqueness TfcTf000.NewtonInverseSecondTail TfcTf000.NewtonCenterUniqueness

private theorem ground_radiusDifference_strictAnti_subcritical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    StrictAntiOn (radiusDifference params u1 u2 theta1 theta2) (Ioo (0 : ℝ) (potential params u1 0)) := by
  have hd : ∀ t ∈ Ioo (0 : ℝ) (potential params u1 0),
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 := by
    simpa only [sourceLevel, if_pos hp2] using
      (ground_radiusDifference_deriv_neg_all hu1 hu2 hN ha w1 w2 theta1 theta2 hA hne)
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun t ht => (differentiableAt_of_deriv_ne_zero (hd t ht).ne).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Ioo] at ht
  exact hd t ht

/-- Actual ordered centers force the weak order of actual Newton masses
needed in G5a. No tail ordering is presumed. -/
theorem ground_tailCoefficient_ge_of_center_lt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    tailCoefficient params u2 ≤ tailCoefficient params u1 := by
  let m : ℝ := (params.N : ℝ) - 2
  let b : ℝ := potential params u1 0 / 2
  have hm : 0 < m := by dsimp only [m]; exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hA0 : 0 < potential params u1 0 := hu1.isSolution.potential_pos hu1.isAdmissible _
  have hb0 : 0 < b := half_pos hA0
  have hbA : b < potential params u1 0 := by dsimp only [b]; linarith
  have hmono := ground_radiusDifference_strictAnti_subcritical hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hA hne
  have hdiff : Tendsto (fun t : ℝ => t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 t)
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u1) ^ (1 / m) - (tailCoefficient params u2) ^ (1 / m))) := by
    have h := (ground_inverse_radius_power_scaled_tendsto hu1 hN ha w1 theta1 (1 : ℝ)).sub
      (ground_inverse_radius_power_scaled_tendsto hu2 hN ha w2 theta2 (1 : ℝ))
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Real.rpow_one, radiusDifference]
    ring
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlow : Tendsto (fun t : ℝ => t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 b)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (ht.rpow_const_nhds_zero (one_div_pos.mpr hm)).mul_const
      (radiusDifference params u1 u2 theta1 theta2 b)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 b ≤
        t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 t := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hb0).filter_mono nhdsWithin_le_nhds] with t ht htb
    have ht0 := mem_Ioi.mp ht
    exact mul_le_mul_of_nonneg_left (hmono ⟨ht0, htb.trans hbA⟩ ⟨hb0, hbA⟩ htb).le
      (Real.rpow_nonneg ht0.le _)
  have hc := le_of_tendsto_of_tendsto hlow hdiff he
  exact (Real.rpow_le_rpow_iff
    (solution_tailCoefficient_pos hu2.isSolution hu2.isAdmissible hN).le
    (solution_tailCoefficient_pos hu1.isSolution hu1.isAdmissible hN).le
    (one_div_pos.mpr hm)).mp (sub_nonneg.mp hc)

/-- Exact original G5a contradiction. Tail coefficient inequality, the
second-tail Delta coefficient and the propagation inputs are all derived. -/
theorem ground_subcritical_not_distinct_of_center_lt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) : False := by
  have hge := ground_tailCoefficient_ge_of_center_lt hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hA hne
  have hellne : tailCoefficient params u1 ≠ tailCoefficient params u2 := fun heq =>
    hne (ground_eq_ae_subcritical_of_tailCoefficient_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 heq)
  have hell : tailCoefficient params u2 < tailCoefficient params u1 := lt_of_le_of_ne hge hellne.symm
  have hm : 0 < (params.N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hpw : (tailCoefficient params u2) ^ (2 / ((params.N : ℝ) - 2)) <
      (tailCoefficient params u1) ^ (2 / ((params.N : ℝ) - 2)) :=
    (Real.rpow_lt_rpow_iff (solution_tailCoefficient_pos hu2.isSolution hu2.isAdmissible hN).le
      (solution_tailCoefficient_pos hu1.isSolution hu1.isAdmissible hN).le (div_pos zero_lt_two hm)).mpr hell
  have hcpos := mul_pos (source_second_pohozaev_coefficient_pos hu1.isAdmissible hN ha hp2) (sub_pos.mpr hpw)
  have hpos := (ground_pohozaevDifference_second_tail_tendsto hu1 hu2 hN ha w1 w2 hp2 theta1 theta2).eventually
    (eventually_gt_nhds hcpos)
  have hA0 : 0 < potential params u1 0 := hu1.isSolution.potential_pos hu1.isAdmissible _
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < potential params u1 0 ∧
      0 < pohozaevDifference params u1 u2 theta1 theta2 t := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hA0).filter_mono nhdsWithin_le_nhds, hpos] with t ht htA htDelta
    have ht0 := mem_Ioi.mp ht
    exact ⟨ht0, htA, (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos ht0 _)).mp htDelta⟩
  obtain ⟨a, ha0, haA, hDelta⟩ := hsmall.exists
  have hneg := ground_pohozaevDifference_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  have hnear : ∀ᶠ t in 𝓝[<] potential params u1 0,
      a < t ∧ t < potential params u1 0 ∧ pohozaevDifference params u1 u2 theta1 theta2 t < 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds haA).filter_mono nhdsWithin_le_nhds, hneg] with t ht htA htDelta
    exact ⟨htA, mem_Iio.mp ht, htDelta⟩
  obtain ⟨b, hab, hbA, hbDelta⟩ := hnear.exists
  have hd := ground_radiusDifference_deriv_neg_all hu1 hu2 hN ha w1 w2 theta1 theta2 hA hne
  have haLevel : sourceLevel params < a := by simpa only [sourceLevel, if_pos hp2] using ha0
  have hfinal := ground_pohozaevDifference_pos_after_interior hu1 hu2 hN ha w1 w2 theta1 theta2
    haLevel hab hbA (hbA.trans hA)
    (fun t ht => hd t ⟨haLevel.trans ht.1, ht.2.trans hbA⟩) hDelta.le
  exact hfinal.not_ge hbDelta.le

/-- Original centered nonnegative nonincreasing radial grounds are unique
a.e. throughout the strict subcritical Newton source parameter range. -/
theorem ground_eq_ae_subcritical {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  rcases lt_trichotomy (potential params u1 0) (potential params u2 0) with hlt | heq | hgt
  · by_contra hne
    exact ground_subcritical_not_distinct_of_center_lt hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hlt hne
  · exact ground_eq_ae_of_center_eq hu1 hu2 hN ha w1 w2 theta1 theta2 heq
  · by_contra hne
    have hnes : ¬ u2 =ᵐ[lebesgue params.N] u1 := fun hs => hne hs.symm
    exact ground_subcritical_not_distinct_of_center_lt hu2 hu1 hN ha w2 w1 hp2 theta2 theta1 hgt hnes

end TfcTf000.NewtonSubcriticalUniqueness
end
end
