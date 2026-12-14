import Conjectures.Tfc.Tf000.ReflectionCenter
import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf010.NearNewtonNonlinearMap
import Conjectures.Tfc.Tf010.NewtonTail
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual original ground-state Newton anchors in the weighted space

F043 / TF008, weighted-map Sections 1 and 4. An actual full-real own-P
original ground state supplies the literal continuous positive Gamma
potential. Its already proved exact Newton tail pays the weighted norm;
its already proved inverse representative pays the signed density equation.
No fixed-point, weighted-tail or prescribed-mass input is added. This
conditional consumer does not assert ground-state existence or nearby
all-ground capture, which remain separate original source obligations.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.NearNewtonAnchor

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonScalar TfcTf000.NearNewtonNonlinearMap
open TfcTf000.NearNewtonRieszMap TfcTf000.NewtonTail TfcTf000.NewtonRepresentation
open TfcTf000.OriginalPositiveInverse TfcTf000.NewtonReaction TfcTf000.ReflectionCenter
open TfcTf000.SmallSetInteraction TfcTf000.NewtonSourceAsymptotics

variable {params : Parameters} {u : Profile params.N}

/-- Orthogonal invariance of the actual potential follows from the original
AE radial density, including the source's null-origin kernel representative. -/
theorem solution_potential_radial
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    potential params u x = potential params u y := by
  let rho : Profile params.N := fun z => |w.radial ‖z‖| ^ params.p
  have hrep : absPow params.p u =ᵐ[lebesgue params.N] rho := by
    filter_upwards [w.ae_eq] with z hz
    simp only [absPow, rho, hz]
  have heq : ∀ z : Space params.N,
      potential params u z = densityPotential params.N params.alpha rho z := by
    intro z
    unfold potential densityPotential
    apply integral_congr_ae
    filter_upwards [hrep] with t ht
    rw [ht]
  rw [heq x, heq y]
  exact densityPotential_radial hp.alpha_lt_N rho
    (fun z t hzt => by simp only [rho, hzt]) hxy

/-- The physical signed reaction is the actual original ground density AE;
zero or negative artificial levels play no role in this original consumer. -/
theorem ground_density_eq_signedReaction_ae
    (hu : IsGroundState params u)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) :
    absPow params.p u =ᵐ[lebesgue params.N]
      (fun x => signedReaction params (potential params u x)) := by
  obtain ⟨hae, hcont, hpos, heq⟩ := ground_canonical_p_lt_two w hu hp2
  filter_upwards [hae] with x hx
  change |u x| ^ params.p = signedReaction params (potential params u x)
  rw [signedReaction_of_pos params (hu.isSolution.potential_pos hu.isAdmissible x),
    sourceReaction, if_pos hp2, branchDensity]
  change |u x| ^ params.p = (positiveGroundRepresentative params u x) ^ params.p
  rw [hx, abs_of_pos (hpos x)]

/-- The exact actual Newton mass tail and local continuity pay the original
weighted supremum. The finite constant is derived, not supplied. -/
theorem ground_potential_physicalClass
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    {sigma : ℝ} (hs : 0 ≤ sigma) (hsm : sigma < (params.N : ℝ) - 2) :
    PhysicalClass sigma (potential params u) := by
  let i : Fin params.N := ⟨0, by omega⟩
  let theta : UnitSphere params.N := ⟨axis i, by
    simpa only [Metric.mem_sphere, dist_zero_right] using axis_norm i⟩
  obtain ⟨hell, hlim⟩ := ground_potential_scaled_tendsto hu hN ha w theta
  have hupper : ∀ᶠ r : ℝ in atTop,
      r ^ ((params.N : ℝ) - 2) * potential params u (r • theta.1) <
        tailCoefficient params u + 1 :=
    hlim.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp hupper
  let R : ℝ := max 1 R0
  have hR1 : 1 ≤ R := le_max_left 1 R0
  have hR0R : R0 ≤ R := le_max_right 1 R0
  let g : Profile params.N := fun x => weight sigma x * potential params u x
  have hg : Continuous g :=
    (weight_continuous sigma).mul (hu.isSolution.potential_continuous hu.isAdmissible)
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : Space params.N) R).exists_bound_of_continuousOn
    hg.continuousOn
  let Ctail : ℝ := (2 : ℝ) ^ sigma * (tailCoefficient params u + 1)
  have hCtail : 0 ≤ Ctail :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) sigma) (by linarith)
  refine ⟨hu.isSolution.potential_continuous hu.isAdmissible,
    fun x y hxy => solution_potential_radial hu.isSolution hu.isAdmissible w hxy,
    max C0 Ctail, hCtail.trans (le_max_right C0 Ctail), ?_⟩
  intro x
  by_cases hxR : ‖x‖ ≤ R
  · have hx : x ∈ Metric.closedBall (0 : Space params.N) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxR
    calc
      weight sigma x * |potential params u x| = ‖g x‖ := by
        simp only [g, Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos sigma x)]
      _ ≤ C0 := hC0 x hx
      _ ≤ max C0 Ctail := le_max_left C0 Ctail
  · let r : ℝ := ‖x‖
    have hrR : R ≤ r := (lt_of_not_ge hxR).le
    have hr1 : 1 ≤ r := hR1.trans hrR
    have hr : 0 < r := zero_lt_one.trans_le hr1
    have hnorm : ‖r • theta.1‖ = r := norm_positive_smul_sphere theta hr
    have hpot : potential params u x = potential params u (r • theta.1) :=
      solution_potential_radial hu.isSolution hu.isAdmissible w hnorm.symm
    have hscaled : r ^ ((params.N : ℝ) - 2) * |potential params u x| ≤
        tailCoefficient params u + 1 := by
      rw [hpot, abs_of_pos (hu.isSolution.potential_pos hu.isAdmissible (r • theta.1))]
      exact (hR0 r (hR0R.trans hrR)).le
    have hweight : (1 + r) ^ sigma ≤ (2 : ℝ) ^ sigma * r ^ sigma := by
      calc
        _ ≤ (2 * r) ^ sigma := Real.rpow_le_rpow (by positivity) (by linarith) hs
        _ = _ := Real.mul_rpow (by norm_num) hr.le
    have hsplit : r ^ sigma = r ^ (sigma - ((params.N : ℝ) - 2)) *
        r ^ ((params.N : ℝ) - 2) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    have hremain : r ^ (sigma - ((params.N : ℝ) - 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 (sub_nonpos.mpr hsm.le)
    have hscaled0 : 0 ≤ r ^ ((params.N : ℝ) - 2) * |potential params u x| :=
      mul_nonneg (Real.rpow_nonneg hr.le _) (abs_nonneg _)
    have hinner : r ^ (sigma - ((params.N : ℝ) - 2)) *
        (r ^ ((params.N : ℝ) - 2) * |potential params u x|) ≤
          tailCoefficient params u + 1 := by
      calc
        _ ≤ 1 * (r ^ ((params.N : ℝ) - 2) * |potential params u x|) :=
          mul_le_mul_of_nonneg_right hremain hscaled0
        _ ≤ 1 * (tailCoefficient params u + 1) :=
          mul_le_mul_of_nonneg_left hscaled zero_le_one
        _ = _ := one_mul _
    calc
      weight sigma x * |potential params u x| = (1 + r) ^ sigma * |potential params u x| := rfl
      _ ≤ ((2 : ℝ) ^ sigma * r ^ sigma) * |potential params u x| :=
        mul_le_mul_of_nonneg_right hweight (abs_nonneg _)
      _ = (2 : ℝ) ^ sigma * (r ^ (sigma - ((params.N : ℝ) - 2)) *
          (r ^ ((params.N : ℝ) - 2) * |potential params u x|)) := by rw [hsplit]; ring
      _ ≤ (2 : ℝ) ^ sigma * (tailCoefficient params u + 1) :=
        mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg (by norm_num) _)
      _ = Ctail := rfl
      _ ≤ max C0 Ctail := le_max_right C0 Ctail

/-- The source weighted space represents the actual Newton potential,
which is nonzero because actual source potential positivity is proved. -/
theorem ground_potential_weighted_exists
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    {sigma : ℝ} (hs : 0 ≤ sigma) (hsm : sigma < (params.N : ℝ) - 2) :
    ∃ V : WeightedRadial params.N sigma,
      physical sigma V = potential params u ∧ V ≠ 0 := by
  obtain ⟨V, hV⟩ := (exists_physical_iff sigma (potential params u)).mpr
    (ground_potential_physicalClass hu hN ha w hs hsm)
  refine ⟨V, hV, ?_⟩
  intro hz
  have hzero : potential params u (0 : Space params.N) = 0 := by
    simpa only [hz, physical_zero, Pi.zero_apply] using (congrFun hV 0).symm
  exact (hu.isSolution.potential_pos hu.isAdmissible 0).ne' hzero

/-- The original own-P ground density pays the literal signed Gamma equation
at its actual alpha, so alpha=2 supplies the Newton fixed point without
inserting a new equation into the original ground-state definition. -/
theorem ground_potential_isFixedPoint
    (hu : IsGroundState params u)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 ≤ sigma)
    (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
    (hσ : sigma + params.alpha ≤ (params.N : ℝ))
    (V : WeightedRadial params.N sigma)
    (hV : physical sigma V = potential params u) :
    nonlinearMap hu.isAdmissible hp2 sigma hs
      hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N hd hσ V = V := by
  apply physical_injective sigma
  rw [physical_nonlinearMap, hV]
  funext x
  unfold densityPotential potential
  apply integral_congr_ae
  filter_upwards [ground_density_eq_signedReaction_ae hu w hp2] with y hy
  rw [hy]
  simp only [potential]

end TfcTf000.NearNewtonAnchor
