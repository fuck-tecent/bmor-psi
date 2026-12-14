import Conjectures.Tfc.Tf001.FinalRadialJump
import Conjectures.Tfc.Tf028.NewtonCenterSecond
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual original compact Newton exterior and boundary flux

F027 / G1.7. Frozen original support and trace theorems determine the support
radius and common level (one at p=2, the exact jump branch level at p>2).
The literal Newton integral then gives the exterior power law and boundary
flux. Strict decrease pays the center/interior level inequalities. None of
these boundary data or exterior identities is an assumption of the consumers.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCompact

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity
open TfcTf000.OriginalPositiveInverse TfcTf000.BoundaryScalar

/-- The fixed source compact level, determined only by the original p and q. -/
def compactLevel (params : Parameters) : ℝ :=
  if params.p = 2 then 1 else boundaryNonlinearity params.p params.q (jumpValue params.p params.q)

/-- Literal zero density outside a radius makes its actual Newton tail zero. -/
theorem radialTail_eq_zero_of_zero_outside {rho : ℝ → ℝ} {R r : ℝ}
    (hz : ∀ s > R, rho s = 0) (hRr : R ≤ r) : radialTail rho r = 0 := by
  rw [radialTail]
  calc
    _ = ∫ s in Ioi r, (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      rw [hz s (hRr.trans_lt hs), mul_zero]
    _ = _ := integral_zero ℝ ℝ

/-- Outside the actual density support, the integrated mass equals the
boundary mass. An arbitrary density value at the boundary is not used. -/
theorem radialMass_eq_of_zero_outside {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {R r : ℝ} (hR : 0 < R) (hz : ∀ s > R, rho s = 0) (hRr : R ≤ r) :
    radialMass N rho r = radialMass N rho R := by
  have hI : IntervalIntegrable (fun s => s ^ ((N : ℝ) - 1) * rho s) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
      (hmass.mono_set Ioc_subset_Ioi_self)
  have hsub : Ioc R r ⊆ Ioi (0 : ℝ) := fun s hs => hR.trans hs.1
  have hIR : IntervalIntegrable (fun s => s ^ ((N : ℝ) - 1) * rho s) volume R r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hRr).2 (hmass.mono_set hsub)
  have hzero : (∫ s in R..r, s ^ ((N : ℝ) - 1) * rho s) = 0 := by
    rw [intervalIntegral.integral_of_le hRr]
    calc
      _ = ∫ s in Ioc R r, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        dsimp only
        rw [hz s hs.1, mul_zero]
      _ = _ := integral_zero ℝ ℝ
  simp only [radialMass]
  rw [← intervalIntegral.integral_add_adjacent_intervals hI hIR, hzero, add_zero]

private theorem support_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (hp2 : 2 ≤ params.p) :
    0 < w.supportRadius ∧
      (∀ s > w.supportRadius, |w.radial s| ^ params.p = 0) ∧
      (∀ x : Space params.N, ‖x‖ = w.supportRadius →
        potential params u x = compactLevel params) := by
  have hp := hu.isAdmissible
  rcases eq_or_lt_of_le hp2 with heq | hgt
  · have hpEq : params.p = 2 := heq.symm
    have hs := ground_support_p_eq_two w hu hpEq
    refine ⟨hs.1, ?_, ?_⟩
    · intro s hsR
      rw [hs.2.2.1 s hsR, abs_zero]
      exact Real.zero_rpow hp.p_pos.ne'
    · intro x hx
      simpa only [compactLevel, if_pos hpEq] using hs.2.2.2.2.2 x hx
  · refine ⟨w.supportRadius_pos hp hu.isSolution hgt, ?_, ?_⟩
    · intro s hsR
      rw [w.radial_zero_outside hp hu.isSolution hgt hsR, abs_zero]
      exact Real.zero_rpow hp.p_pos.ne'
    · intro x hx
      rw [compactLevel, if_neg (ne_of_gt hgt)]
      have heq := w.potential_eq_on_support_sphere hp hu.isSolution hgt x hx
      rw [(w.jump_law_of_groundState hu hgt).2.1] at heq
      exact heq

/-- The source compact radius and boundary level are actual consequences of
the unchanged original ground class, not supplied Newton boundary data. -/
theorem ground_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (hp2 : 2 ≤ params.p) (theta : UnitSphere params.N) :
    0 < w.supportRadius ∧
      potential params u (w.supportRadius • theta.1) = compactLevel params := by
  have hs := support_inputs hu w hp2
  exact ⟨hs.1, hs.2.2 _ (norm_positive_smul_sphere theta hs.1)⟩

private theorem compactLevel_eq_mass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    compactLevel params =
      w.supportRadius ^ (2 - (params.N : ℝ)) *
        radialMass params.N (fun s => |w.radial s| ^ params.p) w.supportRadius /
          ((params.N : ℝ) - 2) := by
  have hs := support_inputs hu w hp2
  have hx : w.supportRadius • theta.1 ≠ 0 := norm_pos_iff.mp (by
    rw [norm_positive_smul_sphere theta hs.1]
    exact hs.1)
  calc
    _ = potential params u (w.supportRadius • theta.1) :=
      (hs.2.2 _ (norm_positive_smul_sphere theta hs.1)).symm
    _ = radialPotential params.N (fun s => |w.radial s| ^ params.p) w.supportRadius := by
      rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
        norm_positive_smul_sphere theta hs.1]
    _ = _ := by
      rw [radialPotential, radialTail_eq_zero_of_zero_outside hs.2.1 le_rfl, add_zero]

/-- G1.7 at every exterior radius, including the support sphere itself, for
the literal original Gamma potential and the exact source fixed level. -/
theorem ground_compact_exterior {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {r : ℝ} (hRr : w.supportRadius ≤ r) :
    potential params u (r • theta.1) =
      compactLevel params * (w.supportRadius / r) ^ ((params.N : ℝ) - 2) := by
  have hs := support_inputs hu w hp2
  have hr : 0 < r := hs.1.trans_le hRr
  have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by
    rw [norm_positive_smul_sphere theta hr]
    exact hr)
  have hmu := radialMass_eq_of_zero_outside
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w) hs.1 hs.2.1 hRr
  have he : 2 - (params.N : ℝ) = -((params.N : ℝ) - 2) := by ring
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
    norm_positive_smul_sphere theta hr, radialPotential, hmu,
    radialTail_eq_zero_of_zero_outside hs.2.1 hRr, add_zero,
    compactLevel_eq_mass hu hN ha w hp2 theta, Real.div_rpow hs.1.le hr.le, he,
    Real.rpow_neg hr.le, Real.rpow_neg hs.1.le]
  field_simp [(Real.rpow_pos_of_pos hs.1 ((params.N : ℝ) - 2)).ne',
    (Real.rpow_pos_of_pos hr ((params.N : ℝ) - 2)).ne', (sub_pos.mpr hNr).ne'] <;> ring

/-- The actual derivative at the support sphere has the source boundary flux,
even at the p>2 jump; it is not a boundary-value premise. -/
theorem ground_compact_boundary_flux {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    deriv (fun t : ℝ => potential params u (t • theta.1)) w.supportRadius =
      -((params.N : ℝ) - 2) * compactLevel params / w.supportRadius := by
  have hR := (support_inputs hu w hp2).1
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hpow : w.supportRadius ^ (2 - (params.N : ℝ)) / w.supportRadius =
      w.supportRadius ^ (1 - (params.N : ℝ)) := by
    have he : (2 - (params.N : ℝ)) - 1 = 1 - (params.N : ℝ) := by ring
    simpa only [Real.rpow_one, he] using
      (Real.rpow_sub hR (2 - (params.N : ℝ)) 1).symm
  rw [(solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hR).deriv,
    radialSlope, compactLevel_eq_mass hu hN ha w hp2 theta, ← hpow]
  field_simp [hR.ne', (sub_pos.mpr hNr).ne'] <;> ring

/-- The actual common compact boundary level is strictly positive. -/
theorem ground_compact_level_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (hp2 : 2 ≤ params.p) (theta : UnitSphere params.N) : 0 < compactLevel params := by
  rw [← (ground_compact_boundary hu w hp2 theta).2]
  exact hu.isSolution.potential_pos hu.isAdmissible _

/-- Strict decrease pays the center height condition of the actual compact
source class, with its exact fixed boundary level. -/
theorem ground_compact_center_gt_level {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) : compactLevel params < potential params u 0 := by
  have hb := ground_compact_boundary hu w hp2 theta
  rw [← hb.2]
  exact ground_potential_center_gt hu hN ha w theta hb.1

/-- Every actual positive interior radius has potential strictly above the
fixed compact level. This is a conclusion, not an interior class hypothesis. -/
theorem ground_compact_potential_gt_level {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) (hrR : r < w.supportRadius) :
    compactLevel params < potential params u (r • theta.1) := by
  have hb := ground_compact_boundary hu w hp2 theta
  rw [← hb.2]
  exact (ground_potential_strictAntiOn hu hN ha w theta) hr.le hb.1.le hrR

end TfcTf000.NewtonCompact
end
end
