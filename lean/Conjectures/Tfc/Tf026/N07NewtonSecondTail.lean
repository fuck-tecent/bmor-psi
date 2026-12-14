import Conjectures.Tfc.Tf026.N07NewtonSubcriticalTailInputs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
