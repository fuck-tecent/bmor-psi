import Conjectures.Tfc.Tf026.N07NewtonDifferentiation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The original Newton mass coefficient at infinity

F027 / G1.4. The remaining weighted mass controls the scaled Newton tail.
The exact original density mass and the already proved angular measure fix
the coefficient. All original strict admissible p regimes and N>=3, alpha=2
are retained. No asymptotic profile, prescribed mass, or compact support is
an input to the original consumers. Full uniqueness remains separate.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation

/-- The source coefficient ell=M/((N-2)*omega), with the actual density mass. -/
def tailCoefficient (params : Parameters) (u : Profile params.N) : ℝ :=
  (∫ y, absPow params.p u y ∂lebesgue params.N) /
    (((params.N : ℝ) - 2) * angularFactor params.N)

/-- Weighted L1 mass supplies the genuine increasing-radius mass limit. -/
theorem radialMass_tendsto_total {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ))) :
    Tendsto (radialMass N rho) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s)) := by
  exact intervalIntegral_tendsto_integral_Ioi 0 hmass tendsto_id

private theorem scaled_tail_bounds {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) {r : ℝ} (hr : 0 < r) :
    0 ≤ r ^ ((N : ℝ) - 2) * radialTail rho r ∧
      r ^ ((N : ℝ) - 2) * radialTail rho r ≤
        ∫ s in Ioi r, s ^ ((N : ℝ) - 1) * rho s := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans hr hs
  have hnn : 0 ≤ radialTail rho r := setIntegral_nonneg measurableSet_Ioi
    (fun s hs => mul_nonneg (lt_trans hr hs).le (hpos s (lt_trans hr hs)))
  refine ⟨mul_nonneg (Real.rpow_nonneg hr.le _) hnn, ?_⟩
  rw [radialTail, ← integral_const_mul]
  apply setIntegral_mono_on ((htail.mono_set hsub).const_mul _) (hmass.mono_set hsub)
    measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := lt_trans hr hs
  have hp : r ^ ((N : ℝ) - 2) ≤ s ^ ((N : ℝ) - 2) :=
    Real.rpow_le_rpow hr.le hs.le (sub_nonneg.mpr hNr)
  have he : ((N : ℝ) - 2) + 1 = (N : ℝ) - 1 := by ring
  have hpow : s ^ ((N : ℝ) - 2) * s = s ^ ((N : ℝ) - 1) := by
    calc
      _ = s ^ ((N : ℝ) - 2) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs0, he]
  calc
    _ ≤ s ^ ((N : ℝ) - 2) * (s * rho s) :=
      mul_le_mul_of_nonneg_right hp (mul_nonneg hs0.le (hpos s hs0))
    _ = _ := by rw [← mul_assoc, hpow]

/-- The tail remainder is bounded by a genuinely integrable remaining mass. -/
theorem radialTail_scaled_tendsto_zero {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) :
    Tendsto (fun r => r ^ ((N : ℝ) - 2) * radialTail rho r) atTop (𝓝 0) := by
  have hb : ∀ᶠ r : ℝ in atTop,
      0 ≤ r ^ ((N : ℝ) - 2) * radialTail rho r ∧
        r ^ ((N : ℝ) - 2) * radialTail rho r ≤
          ∫ s in Ioi r, s ^ ((N : ℝ) - 1) * rho s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact scaled_tail_bounds hN hmass htail hpos hr
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2))
    (tendsto_integral_Ioi_zero (f := fun s => s ^ ((N : ℝ) - 1) * rho s) tendsto_id)

private theorem scaled_radialPotential_eq {N : ℕ} {rho : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) :
    r ^ ((N : ℝ) - 2) * radialPotential N rho r =
      (radialMass N rho r + r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2) := by
  have he : ((N : ℝ) - 2) + (2 - (N : ℝ)) = 0 := by ring
  have hp : r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, he, Real.rpow_zero]
  rw [radialPotential]
  calc
    _ = ((r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ))) * radialMass N rho r +
        r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2) := by ring
    _ = _ := by rw [hp, one_mul]

/-- G1.4 for the actual Newton integral, with its exact total-mass coefficient. -/
theorem radialPotential_scaled_tendsto {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) :
    Tendsto (fun r => r ^ ((N : ℝ) - 2) * radialPotential N rho r) atTop
      (𝓝 ((∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) / ((N : ℝ) - 2))) := by
  have hlim : Tendsto (fun r =>
      (radialMass N rho r + r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2))
      atTop (𝓝 ((∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) / ((N : ℝ) - 2))) := by
    simpa only [add_zero] using
      ((radialMass_tendsto_total hmass).add
        (radialTail_scaled_tendsto_zero hN hmass htail hpos)).div_const ((N : ℝ) - 2)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (scaled_radialPotential_eq hr).symm

private theorem scaled_radialSlope_eq {N : ℕ} {rho : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) :
    -r ^ ((N : ℝ) - 1) * radialSlope N rho r = radialMass N rho r := by
  have he : ((N : ℝ) - 1) + (1 - (N : ℝ)) = 0 := by ring
  have hp : r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, he, Real.rpow_zero]
  rw [radialSlope]
  calc
    _ = (r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) * radialMass N rho r := by ring
    _ = _ := by rw [hp, one_mul]

/-- The actual potential derivative, rather than an assumed radial slope, has the mass limit. -/
theorem radialPotential_flux_tendsto {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ))) :
    Tendsto (fun r => -r ^ ((N : ℝ) - 1) * deriv (radialPotential N rho) r) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s)) := by
  apply (radialMass_tendsto_total hmass).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [(radialPotential_hasDerivAt_of_mass hN hmass hr).deriv, scaled_radialSlope_eq hr]

/-- The actual original density inputs also pay the first moment at the origin. -/
theorem solution_radialTail_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hN : 3 ≤ params.N)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    IntegrableOn (fun s => s * (|w.radial s| ^ params.p)) (Ioi (0 : ℝ)) := by
  have hrep : absPow params.p u =ᵐ[lebesgue params.N]
      (fun y => |w.radial ‖y‖| ^ params.p) := by
    filter_upwards [w.ae_eq] with y hy
    simp only [absPow, hy]
  have hrho : Integrable (fun y : Space params.N => |w.radial ‖y‖| ^ params.p)
      (lebesgue params.N) := (hu.density_integrable hp).congr hrep
  obtain ⟨R, hR, K, hK, hb⟩ := hu.density_locally_bounded hp 0
  have hlocal : ∃ R > 0, ∃ K ≥ 0, ∀ᵐ y ∂lebesgue params.N,
      y ∈ Metric.ball (0 : Space params.N) R → ‖|w.radial ‖y‖| ^ params.p‖ ≤ K := by
    refine ⟨R, hR, K, hK, ?_⟩
    filter_upwards [hb, hrep] with y hy hyeq hball
    rw [← hyeq]
    exact hy hball
  exact firstMoment_integrable (rho := fun s => |w.radial s| ^ params.p) hN hrho hlocal

/-- The radial total mass is the actual spatial mass divided by the proved angular measure. -/
theorem solution_radial_totalMass_eq {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hN : 3 ≤ params.N)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * (|w.radial s| ^ params.p)) =
      (∫ y, absPow params.p u y ∂lebesgue params.N) / angularFactor params.N := by
  let rho : ℝ → ℝ := fun s => |w.radial s| ^ params.p
  have hrep : absPow params.p u =ᵐ[lebesgue params.N] fun y => rho ‖y‖ := by
    filter_upwards [w.ae_eq] with y hy
    simp only [absPow, rho, hy]
  have hrho : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N) :=
    (hu.density_integrable hp).congr hrep
  have hcast : ((params.N - 1 : ℕ) : ℝ) = (params.N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ params.N), Nat.cast_one]
  have hmass : (∫ y, absPow params.p u y ∂lebesgue params.N) =
      angularFactor params.N *
        (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * rho s) := by
    rw [integral_congr_ae hrep, integral_eq_polar (by omega : 1 ≤ params.N) hrho,
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hn : ∀ η : UnitSphere params.N, ‖s • η.1‖ = s :=
      fun η => norm_positive_smul_sphere η (mem_Ioi.mp hs)
    simp only [hn, integral_const, smul_eq_mul, angularMeasure_mass hN]
    rw [← Real.rpow_natCast, hcast]
    ring
  rw [hmass]
  dsimp only [rho]
  field_simp [(angularFactor_pos hN).ne']

/-- The exact source coefficient is positive for every original solution. -/
theorem solution_tailCoefficient_pos {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hN : 3 ≤ params.N) :
    0 < tailCoefficient params u := by
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  exact div_pos (hu.density_integral_pos hp)
    (mul_pos (sub_pos.mpr hNr) (angularFactor_pos hN))

/-- G1.4 for the literal original Gamma potential, with no assumed tail or mass value. -/
theorem solution_potential_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N) :
    Tendsto (fun r => r ^ ((params.N : ℝ) - 2) * potential params u (r • θ.1))
      atTop (𝓝 (tailCoefficient params u)) := by
  have hlim := radialPotential_scaled_tendsto hN
    (solution_radialMass_integrable hu hp hN w) (solution_radialTail_integrable hu hp hN w)
    (fun s _ => Real.rpow_nonneg (abs_nonneg (w.radial s)) params.p)
  have hvalue :
      (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * (|w.radial s| ^ params.p)) /
        ((params.N : ℝ) - 2) = tailCoefficient params u := by
    rw [solution_radial_totalMass_eq hu hp hN w]
    simp only [tailCoefficient, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hx : r • θ.1 ≠ 0 := norm_pos_iff.mp (by
    rw [norm_positive_smul_sphere θ hr]
    exact hr)
  rw [solution_potential_eq_newton hu hp hN ha w hx, norm_positive_smul_sphere θ hr]

/-- The actual original derivative has the same normalized total-mass flux limit. -/
theorem solution_potential_flux_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N) :
    Tendsto (fun r => -r ^ ((params.N : ℝ) - 1) *
      deriv (fun t => potential params u (t • θ.1)) r) atTop
      (𝓝 ((∫ y, absPow params.p u y ∂lebesgue params.N) / angularFactor params.N)) := by
  have hlim := radialMass_tendsto_total (solution_radialMass_integrable hu hp hN w)
  rw [solution_radial_totalMass_eq hu hp hN w] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [(solution_potential_hasDerivAt hu hp hN ha w θ hr).deriv, scaled_radialSlope_eq hr]

/-- The original own-P ground states consume the exact positive tail coefficient. -/
theorem ground_potential_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N) :
    0 < tailCoefficient params u ∧
      Tendsto (fun r => r ^ ((params.N : ℝ) - 2) * potential params u (r • θ.1))
        atTop (𝓝 (tailCoefficient params u)) :=
  ⟨solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN,
    solution_potential_scaled_tendsto hu.isSolution hu.isAdmissible hN ha w θ⟩

end TfcTf000.NewtonTail
