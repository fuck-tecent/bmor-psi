import Conjectures.Tfc.Tf010.NewtonCenterSecond
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Every original radial Newton ground potential strictly decreases

F027 / G1. The actual positive center density limit gives positive integrated
mass at a small radius. Nonnegative density makes the mass monotone, hence
positive at every positive radius. The already proved actual derivative is
therefore negative. Continuity and the scalar mean value theorem give strict
decrease on all nonnegative radii, including through the compact density jump.
No positive mass, strict derivative sign or monotonic potential is assumed.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonMonotonicity

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonCenterSecond

/-- Nonnegative actual source density makes the integrated mass monotone. -/
theorem radialMass_mono_of_nonneg {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    radialMass N rho a ≤ radialMass N rho b := by
  have hb : 0 < b := ha.trans_le hab
  have hnn : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) b),
      0 ≤ s ^ ((N : ℝ) - 1) * rho s := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Eventually.of_forall (fun s hs =>
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (hpos s hs.1))
  have hsub : Ioc (0 : ℝ) a ⊆ Ioc (0 : ℝ) b := fun s hs => ⟨hs.1, hs.2.trans hab⟩
  simp only [radialMass, intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_of_le hb.le]
  exact setIntegral_mono_set (hmass.mono_set Ioc_subset_Ioi_self) hnn (Filter.Eventually.of_forall (fun _ hx => hsub hx))

/-- The original ground data pay positive mass at EVERY positive radius;
the positivity premise is not smuggled into the Newton derivative consumer. -/
theorem ground_radialMass_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) {r : ℝ} (hr : 0 < r) :
    0 < radialMass params.N (fun s => |w.radial s| ^ params.p) r := by
  have hm := solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w
  obtain ⟨L, hL, hlim⟩ := TfcTf000.OriginalPositiveInverse.ground_radial_density_origin w hu
  have hNr : (0 : ℝ) < params.N := by exact_mod_cast (by omega : 0 < params.N)
  have hmean := radialMass_scaled_tendsto_origin (by omega : 1 ≤ params.N) hm hlim
  have hpmean : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < radialMass params.N (fun s => |w.radial s| ^ params.p) t / t ^ params.N :=
    hmean.eventually (Ioi_mem_nhds (div_pos hL hNr))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < r ∧
      0 < radialMass params.N (fun s => |w.radial s| ^ params.p) t / t ^ params.N := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds, hpmean] with t ht htr hp
    exact ⟨mem_Ioi.mp ht, htr, hp⟩
  obtain ⟨t, ht, htr, hp⟩ := hsmall.exists
  have hmt : 0 < radialMass params.N (fun s => |w.radial s| ^ params.p) t := by
    have hh := (lt_div_iff₀ (pow_pos ht params.N)).mp hp
    simpa only [zero_mul] using hh
  exact hmt.trans_le (radialMass_mono_of_nonneg hm
    (fun s _ => Real.rpow_nonneg (abs_nonneg (w.radial s)) params.p) ht htr.le)

/-- The literal original potential derivative is strictly negative at every
positive radius, including a support interface. -/
theorem ground_potential_deriv_neg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    deriv (fun t : ℝ => potential params u (t • theta.1)) r < 0 := by
  rw [solution_potential_deriv hu.isSolution hu.isAdmissible hN ha w theta hr]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (ground_radialMass_pos hu hN w hr))
    (Real.rpow_pos_of_pos hr _)

/-- The source strict decrease is a consequence on ALL nonnegative radii,
not an extra radial-potential condition in an ODE class. -/
theorem ground_potential_strictAntiOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    StrictAntiOn (fun t : ℝ => potential params u (t • theta.1)) (Ici (0 : ℝ)) := by
  have hray : Continuous (fun t : ℝ => t • theta.1) := by fun_prop
  apply strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ))
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousOn
  intro r hr
  have hr0 : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
  exact ground_potential_deriv_neg hu hN ha w theta hr0

/-- The center height exceeds every positive-radius value of the ACTUAL
original Newton potential, in particular its eventual compact boundary level. -/
theorem ground_potential_center_gt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) : potential params u (r • theta.1) < potential params u 0 := by
  simpa only [zero_smul] using (ground_potential_strictAntiOn hu hN ha w theta)
    (by change (0 : ℝ) ≤ 0; exact le_rfl) hr.le hr

end TfcTf000.NewtonMonotonicity
